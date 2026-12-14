#include <stdio.h>
#include <stdarg.h>
#include <assert.h>
#include <stdlib.h>
#include <string.h>


#include "parser.h"
#include "ir.h"

#define NUM_ALLOC_REGS 10
#define FIRST_CALLEE_SAVED 5

static FILE *out;
static IRFunc *cur_fn;

static const char *argreg8[]  = {"%dil", "%sil", "%dl", "%cl", "%r8b", "%r9b"};
static const char *argreg16[] = {"%di",  "%si",  "%dx", "%cx", "%r8w", "%r9w"};
static const char *argreg32[] = {"%edi", "%esi", "%edx", "%ecx", "%r8d", "%r9d"};
static const char *argreg64[] = {"%rdi", "%rsi", "%rdx", "%rcx", "%r8", "%r9"};


static const char *alloc_reg64[NUM_ALLOC_REGS] = {
    "%rsi", "%r8", "%r9", "%r10", "%r11",      // 0..4: caller-saved (safe from %rax/%rcx/%rdx/%rdi)
    "%rbx", "%r12", "%r13", "%r14", "%r15"     // 5..9: callee-saved
};

static const char *alloc_reg32[NUM_ALLOC_REGS] = {
    "%esi", "%r8d", "%r9d", "%r10d", "%r11d",
    "%ebx", "%r12d", "%r13d", "%r14d", "%r15d"
};

static const char *alloc_reg16[NUM_ALLOC_REGS] = {
    "%si", "%r8w", "%r9w", "%r10w", "%r11w",
    "%bx", "%r12w", "%r13w", "%r14w", "%r15w"
};

static const char *alloc_reg8[NUM_ALLOC_REGS] = {
    "%sil", "%r8b", "%r9b", "%r10b", "%r11b",
    "%bl", "%r12b", "%r13b", "%r14b", "%r15b"
};


static int *temp_slot_map;
static Obj **direct_local_var; // Non-NULL if temp_id is an IR_ADDR_LOCAL used ONLY in LOAD/STORE
static Obj **direct_call_fn;
static int active_temp_count;

static int *temp_reg;                        // -1 if spilled to stack, else 0..11
static bool callee_reg_used[NUM_ALLOC_REGS]; // Tracks which callee-saved regs need push/pop

typedef struct {
    int temp_id;
    int start;
    int end;
    bool crosses_call;
    bool is_float;
} LiveInterval;


static void emit_asm(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(out, "  ");
    vfprintf(out, fmt, ap);
    fprintf(out, "\n");
    va_end(ap);
}

static int align_to(int n, int align) {
    return (n + align - 1) / align * align;
}

static bool is_flonum(Type *ty) {
    return ty && (ty->kind == TY_FLOAT || ty->kind == TY_DOUBLE || ty->kind == TY_LDOUBLE);
}

static void build_temp_slot_map(IRFunc *fn) {
    int cap = fn->temp_count > 0 ? fn->temp_count : 1;
    temp_slot_map = malloc(cap * sizeof(int));
    direct_local_var = calloc(cap, sizeof(Obj *));
    direct_call_fn = calloc(cap, sizeof(Obj *));
    int *use_count = calloc(cap, sizeof(int));

    for (int i = 0; i < cap; i++)
        temp_slot_map[i] = -1;

    // 1. Record candidate direct local addresses and direct function addresses
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_ADDR_LOCAL && in->dst.kind == OP_TEMP) {
            if (in->src1.var->align <= 16)
                direct_local_var[in->dst.temp_id] = in->src1.var;
        } else if (in->op == IR_ADDR_GLOBAL && in->dst.kind == OP_TEMP &&
                   in->src1.var && in->src1.var->is_function) {
            direct_call_fn[in->dst.temp_id] = in->src1.var;
        }
    }

    // 2. Disqualify candidates used outside their fast-path roles
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_ADDR_LOCAL || in->op == IR_ADDR_GLOBAL)
            continue;

        if (in->op == IR_LOAD) {
            if (in->src1.kind == OP_TEMP) {
                direct_call_fn[in->src1.temp_id] = NULL;
                if (!direct_local_var[in->src1.temp_id])
                    use_count[in->src1.temp_id]++;
            }
            if (in->dst.kind == OP_TEMP)
                use_count[in->dst.temp_id]++;
            continue;
        }

        if (in->op == IR_STORE) {
            if (in->src1.kind == OP_TEMP) {
                direct_call_fn[in->src1.temp_id] = NULL;
                if (!direct_local_var[in->src1.temp_id])
                    use_count[in->src1.temp_id]++;
            }
            if (in->src2.kind == OP_TEMP) {
                direct_local_var[in->src2.temp_id] = NULL;
                direct_call_fn[in->src2.temp_id] = NULL;
                use_count[in->src2.temp_id]++;
            }
            continue;
        }

        if (in->op == IR_CALL) {
            // src1 is the call target; keep direct_call_fn[src1] eligible
            if (in->src1.kind == OP_TEMP) {
                direct_local_var[in->src1.temp_id] = NULL;
                if (!direct_call_fn[in->src1.temp_id])
                    use_count[in->src1.temp_id]++;
            }
            if (in->dst.kind == OP_TEMP)
                use_count[in->dst.temp_id]++;
            continue;
        }

        // Any other use (e.g., passing function pointer as an argument) needs real address
        Operand ops[3] = { in->dst, in->src1, in->src2 };
        for (int i = 0; i < 3; i++) {
            if (ops[i].kind == OP_TEMP) {
                direct_local_var[ops[i].temp_id] = NULL;
                direct_call_fn[ops[i].temp_id] = NULL;
                use_count[ops[i].temp_id]++;
            }
        }
    }

    // 3. Allocate stack slots only for remaining temporaries
    active_temp_count = 0;
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_ADDR_LOCAL && in->dst.kind == OP_TEMP &&
            direct_local_var[in->dst.temp_id] != NULL) {
            continue;
        }
        if (in->op == IR_ADDR_GLOBAL && in->dst.kind == OP_TEMP &&
            direct_call_fn[in->dst.temp_id] != NULL) {
            continue;
        }

        Operand ops[3] = { in->dst, in->src1, in->src2 };
        for (int i = 0; i < 3; i++) {
            if (ops[i].kind == OP_TEMP) {
                int id = ops[i].temp_id;
                if (temp_slot_map[id] == -1 &&
                    ((!direct_local_var[id] && !direct_call_fn[id]) || use_count[id] > 0)) {
                    temp_slot_map[id] = active_temp_count++;
                }
            }
        }
    }

    free(use_count);
}

// Stack offset for virtual temporary tN (placed below C local variables)
static int temp_offset(int temp_id) {
    int slot = temp_slot_map[temp_id];
    assert(slot >= 0 && "referencing unmapped virtual temporary");
    return -(cur_fn->fn_obj->stack_size + (slot + 1) * 8);
}

// Load an integer/pointer Operand into a 64-bit general-purpose register
static void load_op_gpr(Operand op, const char *reg64, const char *reg32) {
    if (op.kind == OP_IMM) {
        emit_asm("movq $%lld, %s", (long long)op.ival, reg64);
        return;
    }
    assert(op.kind == OP_TEMP);
    int sz = op.ty ? op.ty->size : 8;
    bool uns = op.ty ? op.ty->is_unsigned : false;
    int r = temp_reg[op.temp_id];

    if (r >= 0) {
        if (sz == 1) {
            emit_asm("%s %s, %s", uns ? "movzbl" : "movsbl", alloc_reg8[r], reg32);
        } else if (sz == 2) {
            emit_asm("%s %s, %s", uns ? "movzwl" : "movswl", alloc_reg16[r], reg32);
        } else if (sz == 4) {
            if (uns) {
                if (strcmp(alloc_reg32[r], reg32) != 0)
                    emit_asm("movl %s, %s", alloc_reg32[r], reg32);
            } else {
                emit_asm("movslq %s, %s", alloc_reg32[r], reg64);
            }
        } else {
            if (strcmp(alloc_reg64[r], reg64) != 0)
                emit_asm("movq %s, %s", alloc_reg64[r], reg64);
        }
        return;
    }

    // Spilled temporary fallback
    int off = temp_offset(op.temp_id);
    if (sz == 1) {
        emit_asm("%s %d(%%rbp), %s", uns ? "movzbl" : "movsbl", off, reg32);
    } else if (sz == 2) {
        emit_asm("%s %d(%%rbp), %s", uns ? "movzwl" : "movswl", off, reg32);
    } else if (sz == 4) {
        if (uns)
            emit_asm("movl %d(%%rbp), %s", off, reg32);
        else
            emit_asm("movslq %d(%%rbp), %s", off, reg64);
    } else {
        emit_asm("movq %d(%%rbp), %s", off, reg64);
    }
}

static void store_temp_gpr(Operand dst, const char *reg64) {
    assert(dst.kind == OP_TEMP);
    int r = temp_reg[dst.temp_id];
    if (r >= 0) {
        if (strcmp(reg64, alloc_reg64[r]) != 0)
            emit_asm("movq %s, %s", reg64, alloc_reg64[r]);
        return;
    }
    emit_asm("movq %s, %d(%%rbp)", reg64, temp_offset(dst.temp_id));
}

// Load a floating-point Operand into %xmm0 or %xmm1
static void load_op_xmm(Operand op, int xmm_idx) {
    if (op.kind == OP_FIMM) {
        if (op.ty && op.ty->kind == TY_FLOAT) {
            union { float f; uint32_t u; } u = { .f = (float)op.fval };
            emit_asm("movl $0x%x, %%eax", u.u);
            emit_asm("movd %%eax, %%xmm%d", xmm_idx);
        } else {
            union { double d; uint64_t u; } u = { .d = (double)op.fval };
            emit_asm("movabsq $0x%llx, %%rax", (unsigned long long)u.u);
            emit_asm("movq %%rax, %%xmm%d", xmm_idx);
        }
        return;
    }
    assert(op.kind == OP_TEMP);
    int off = temp_offset(op.temp_id);
    if (op.ty && op.ty->kind == TY_FLOAT)
        emit_asm("movss %d(%%rbp), %%xmm%d", off, xmm_idx);
    else
        emit_asm("movsd %d(%%rbp), %%xmm%d", off, xmm_idx);
}

static void store_temp_xmm(Operand dst, int xmm_idx) {
    assert(dst.kind == OP_TEMP);
    int off = temp_offset(dst.temp_id);
    if (dst.ty && dst.ty->kind == TY_FLOAT)
        emit_asm("movss %%xmm%d, %d(%%rbp)", xmm_idx, off);
    else
        emit_asm("movsd %%xmm%d, %d(%%rbp)", xmm_idx, off);
}

// Emit type conversion between integer/pointer/float types
static void emit_cast(Operand dst, Operand src) {
    Type *from = src.ty;
    Type *to = dst.ty;

    if (is_flonum(from) && is_flonum(to)) {
        load_op_xmm(src, 0);
        if (from->kind == TY_FLOAT && to->kind != TY_FLOAT)
            emit_asm("cvtss2sd %%xmm0, %%xmm0");
        else if (from->kind != TY_FLOAT && to->kind == TY_FLOAT)
            emit_asm("cvtsd2ss %%xmm0, %%xmm0");
        store_temp_xmm(dst, 0);
        return;
    }

    if (is_flonum(from) && !is_flonum(to)) {
        load_op_xmm(src, 0);
        if (from->kind == TY_FLOAT)
            emit_asm("cvttss2siq %%xmm0, %%rax");
        else
            emit_asm("cvttsd2siq %%xmm0, %%rax");
        store_temp_gpr(dst, "%rax");
        return;
    }

    if (!is_flonum(from) && is_flonum(to)) {
        load_op_gpr(src, "%rax", "%eax");
        if (to->kind == TY_FLOAT)
            emit_asm("cvtsi2ssq %%rax, %%xmm0");
        else
            emit_asm("cvtsi2sdq %%rax, %%xmm0");
        store_temp_xmm(dst, 0);
        return;
    }

    // Integer / pointer cast
    load_op_gpr(src, "%rax", "%eax");
    if (to->kind == TY_BOOL) {
        emit_asm("cmpq $0, %%rax");
        emit_asm("setne %%al");
        emit_asm("movzbl %%al, %%eax");
    } else if (to->size == 1) {
        emit_asm("%s %%al, %%eax", to->is_unsigned ? "movzbl" : "movsbl");
    } else if (to->size == 2) {
        emit_asm("%s %%ax, %%eax", to->is_unsigned ? "movzwl" : "movswl");
    } else if (to->size == 4) {
        if (to->is_unsigned)
            emit_asm("movl %%eax, %%eax");
        else
            emit_asm("movslq %%eax, %%rax");
    }
    store_temp_gpr(dst, "%rax");
}

static const char *obj_symbol(Obj *obj) {
    return obj->asm_name ? obj->asm_name : obj->name;
}

static void gen_ir_inst(IRInst *in, Operand *pending_args, int *pending_arg_cap) {
    switch (in->op) {
    case IR_LABEL:
        fprintf(out, "%s:\n", in->src1.label);
        return;

    case IR_JMP:
        emit_asm("jmp %s", in->src1.label);
        return;

    case IR_JZ:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("cmpq $0, %%rax");
        emit_asm("je %s", in->src2.label);
        return;

    case IR_JNZ:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("cmpq $0, %%rax");
        emit_asm("jne %s", in->src2.label);
        return;

    case IR_IMM:
        emit_asm("movq $%lld, %%rax", (long long)in->src1.ival);
        store_temp_gpr(in->dst, "%rax");
        return;

    case IR_FIMM:
        load_op_xmm(in->src1, 0);
        store_temp_xmm(in->dst, 0);
        return;

    case IR_MOV:
        if (is_flonum(in->dst.ty)) {
            load_op_xmm(in->src1, 0);
            store_temp_xmm(in->dst, 0);
        } else {
            load_op_gpr(in->src1, "%rax", "%eax");
            store_temp_gpr(in->dst, "%rax");
        }
        return;

    case IR_CAST:
        emit_cast(in->dst, in->src1);
        return;

    case IR_ADDR_LOCAL:
        if (in->dst.kind == OP_TEMP && direct_local_var[in->dst.temp_id] != NULL)
            return;
        emit_asm("leaq %d(%%rbp), %%rax", in->src1.var->offset);
        if (in->src1.var->align > 16) {
            emit_asm("addq $%d, %%rax", in->src1.var->align - 1);
            emit_asm("andq $-%d, %%rax", in->src1.var->align);
        }
        store_temp_gpr(in->dst, "%rax");
        return;

    case IR_ADDR_GLOBAL: {
        // Direct calls emit `call func@PLT` directly without materializing an address
        if (in->dst.kind == OP_TEMP && direct_call_fn[in->dst.temp_id] != NULL)
            return;

        Obj *var = in->src1.var;
        const char* sym = obj_symbol(var);
        if (!var->is_definition && !var->is_static) {
            // Function pointer to an external symbol (e.g., `void *fp = printf;`)
            emit_asm("movq %s@GOTPCREL(%%rip), %%rax", sym);
        } else {
            emit_asm("leaq %s(%%rip), %%rax", sym);
        }
        store_temp_gpr(in->dst, "%rax");
        return;
    }

    case IR_LOAD: {
        Type *ty = in->dst.ty;

        // Fast path: direct load from local variable offset(%rbp)
        if (in->src1.kind == OP_TEMP && direct_local_var[in->src1.temp_id] != NULL) {
            int off = direct_local_var[in->src1.temp_id]->offset;
            if (is_flonum(ty)) {
                if (ty->kind == TY_FLOAT)
                    emit_asm("movss %d(%%rbp), %%xmm0", off);
                else
                    emit_asm("movsd %d(%%rbp), %%xmm0", off);
                store_temp_xmm(in->dst, 0);
                return;
            }
            int dst_r = (in->dst.kind == OP_TEMP) ? temp_reg[in->dst.temp_id] : -1;
            const char *d64 = (dst_r >= 0) ? alloc_reg64[dst_r] : "%rax";
            const char *d32 = (dst_r >= 0) ? alloc_reg32[dst_r] : "%eax";

            if (ty->size == 1)
                emit_asm("%s %d(%%rbp), %s", ty->is_unsigned ? "movzbl" : "movsbl", off, d32);
            else if (ty->size == 2)
                emit_asm("%s %d(%%rbp), %s", ty->is_unsigned ? "movzwl" : "movswl", off, d32);
            else if (ty->size == 4)
                emit_asm("%s %d(%%rbp), %s", ty->is_unsigned ? "movl" : "movslq", off,
                         ty->is_unsigned ? d32 : d64);
            else
                emit_asm("movq %d(%%rbp), %s", off, d64);

            if (dst_r < 0)
                store_temp_gpr(in->dst, "%rax");
            return;
        }

        // General pointer dereference
        load_op_gpr(in->src1, "%rax", "%eax");
        if (is_flonum(ty)) {
            if (ty->kind == TY_FLOAT)
                emit_asm("movss (%%rax), %%xmm0");
            else
                emit_asm("movsd (%%rax), %%xmm0");
            store_temp_xmm(in->dst, 0);
            return;
        }
        if (ty->size == 1)
            emit_asm("%s (%%rax), %%eax", ty->is_unsigned ? "movzbl" : "movsbl");
        else if (ty->size == 2)
            emit_asm("%s (%%rax), %%eax", ty->is_unsigned ? "movzwl" : "movswl");
        else if (ty->size == 4)
            emit_asm("%s (%%rax), %s", ty->is_unsigned ? "movl" : "movslq",
                     ty->is_unsigned ? "%eax" : "%rax");
        else
            emit_asm("movq (%%rax), %%rax");
        store_temp_gpr(in->dst, "%rax");
        return;
    }

    case IR_STORE: {
        Type *ty = in->src2.ty;

        // Fast path: direct store to local variable offset(%rbp)
        if (in->src1.kind == OP_TEMP && direct_local_var[in->src1.temp_id] != NULL) {
            int off = direct_local_var[in->src1.temp_id]->offset;
            if (is_flonum(ty)) {
                load_op_xmm(in->src2, 0);
                if (ty->kind == TY_FLOAT)
                    emit_asm("movss %%xmm0, %d(%%rbp)", off);
                else
                    emit_asm("movsd %%xmm0, %d(%%rbp)", off);
                return;
            }
            if (in->src2.kind == OP_IMM) {
                if (ty->size == 1)
                    emit_asm("movb $%lld, %d(%%rbp)", (long long)(int8_t)in->src2.ival, off);
                else if (ty->size == 2)
                    emit_asm("movw $%lld, %d(%%rbp)", (long long)(int16_t)in->src2.ival, off);
                else if (ty->size == 4)
                    emit_asm("movl $%lld, %d(%%rbp)", (long long)(int32_t)in->src2.ival, off);
                else
                    emit_asm("movq $%lld, %d(%%rbp)", (long long)in->src2.ival, off);
                return;
            }
            load_op_gpr(in->src2, "%rax", "%eax");
            if (ty->size == 1)
                emit_asm("movb %%al, %d(%%rbp)", off);
            else if (ty->size == 2)
                emit_asm("movw %%ax, %d(%%rbp)", off);
            else if (ty->size == 4)
                emit_asm("movl %%eax, %d(%%rbp)", off);
            else
                emit_asm("movq %%rax, %d(%%rbp)", off);
            return;
        }

        // General pointer store
        load_op_gpr(in->src1, "%rdi", "%edi");
        if (is_flonum(ty)) {
            load_op_xmm(in->src2, 0);
            if (ty->kind == TY_FLOAT)
                emit_asm("movss %%xmm0, (%%rdi)");
            else
                emit_asm("movsd %%xmm0, (%%rdi)");
            return;
        }
        load_op_gpr(in->src2, "%rax", "%eax");
        if (ty->size == 1)
            emit_asm("movb %%al, (%%rdi)");
        else if (ty->size == 2)
            emit_asm("movw %%ax, (%%rdi)");
        else if (ty->size == 4)
            emit_asm("movl %%eax, (%%rdi)");
        else
            emit_asm("movq %%rax, (%%rdi)");
        return;
    }

    case IR_MEMZERO:
        emit_asm("leaq %d(%%rbp), %%rdi", in->src1.var->offset);
        emit_asm("movl $0, %%eax");
        emit_asm("movl $%d, %%ecx", in->src1.var->ty->size);
        emit_asm("rep stosb");
        return;

    case IR_MEMCPY:
        load_op_gpr(in->dst, "%rdi", "%edi");
        load_op_gpr(in->src1, "%rsi", "%esi");
        emit_asm("movl $%d, %%ecx", in->aux);
        emit_asm("rep movsb");
        return;

    case IR_NEG:
        if (is_flonum(in->dst.ty)) {
            load_op_xmm(in->src1, 1);
            emit_asm("xorpd %%xmm0, %%xmm0");
            emit_asm(in->dst.ty->kind == TY_FLOAT ? "subss %%xmm1, %%xmm0" : "subsd %%xmm1, %%xmm0");
            store_temp_xmm(in->dst, 0);
        } else {
            load_op_gpr(in->src1, "%rax", "%eax");
            emit_asm("negq %%rax");
            store_temp_gpr(in->dst, "%rax");
        }
        return;

    case IR_BITNOT:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("notq %%rax");
        store_temp_gpr(in->dst, "%rax");
        return;

    case IR_NOT:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("cmpq $0, %%rax");
        emit_asm("sete %%al");
        emit_asm("movzbl %%al, %%eax");
        store_temp_gpr(in->dst, "%rax");
        return;

    case IR_ADD: case IR_SUB: case IR_MUL: case IR_DIV: case IR_MOD:
    case IR_BITAND: case IR_BITOR: case IR_BITXOR:
    case IR_SHL: case IR_SHR:
    case IR_EQ: case IR_NE: case IR_LT: case IR_LE: {
        // Floating-point binary operations
        if (is_flonum(in->src1.ty)) {
            bool is_f32 = (in->src1.ty->kind == TY_FLOAT);
            load_op_xmm(in->src1, 0);
            load_op_xmm(in->src2, 1);

            switch (in->op) {
            case IR_ADD: emit_asm(is_f32 ? "addss %%xmm1, %%xmm0" : "addsd %%xmm1, %%xmm0"); break;
            case IR_SUB: emit_asm(is_f32 ? "subss %%xmm1, %%xmm0" : "subsd %%xmm1, %%xmm0"); break;
            case IR_MUL: emit_asm(is_f32 ? "mulss %%xmm1, %%xmm0" : "mulsd %%xmm1, %%xmm0"); break;
            case IR_DIV: emit_asm(is_f32 ? "divss %%xmm1, %%xmm0" : "divsd %%xmm1, %%xmm0"); break;
            case IR_EQ:
            case IR_NE:
            case IR_LT:
            case IR_LE:
                emit_asm(is_f32 ? "ucomiss %%xmm1, %%xmm0" : "ucomisd %%xmm1, %%xmm0");
                if (in->op == IR_EQ)      emit_asm("sete %%al");
                else if (in->op == IR_NE) emit_asm("setne %%al");
                else if (in->op == IR_LT) emit_asm("setb %%al");
                else if (in->op == IR_LE) emit_asm("setbe %%al");
                emit_asm("movzbl %%al, %%eax");
                store_temp_gpr(in->dst, "%rax");
                return;
            default:
                break;
            }
            store_temp_xmm(in->dst, 0);
            return;
        }

        // Integer & pointer binary operations
        bool is_64 = (in->src1.ty && in->src1.ty->size == 8);
        bool is_uns = (in->src1.ty && in->src1.ty->is_unsigned);
        const char *ax = is_64 ? "%rax" : "%eax";
        const char *di = is_64 ? "%rdi" : "%edi";

        load_op_gpr(in->src1, "%rax", "%eax");
        load_op_gpr(in->src2, "%rdi", "%edi");

        switch (in->op) {
        case IR_ADD:    emit_asm("add%c %s, %s", is_64 ? 'q' : 'l', di, ax); break;
        case IR_SUB:    emit_asm("sub%c %s, %s", is_64 ? 'q' : 'l', di, ax); break;
        case IR_MUL:    emit_asm("imul%c %s, %s", is_64 ? 'q' : 'l', di, ax); break;
        case IR_BITAND: emit_asm("and%c %s, %s", is_64 ? 'q' : 'l', di, ax); break;
        case IR_BITOR:  emit_asm("or%c %s, %s",  is_64 ? 'q' : 'l', di, ax); break;
        case IR_BITXOR: emit_asm("xor%c %s, %s", is_64 ? 'q' : 'l', di, ax); break;
        case IR_SHL:
            emit_asm("movl %%edi, %%ecx");
            emit_asm("shl%c %%cl, %s", is_64 ? 'q' : 'l', ax);
            break;
        case IR_SHR:
            emit_asm("movl %%edi, %%ecx");
            emit_asm("%s%c %%cl, %s", is_uns ? "shr" : "sar", is_64 ? 'q' : 'l', ax);
            break;
        case IR_DIV:
        case IR_MOD:
            if (is_uns) {
                emit_asm("xorl %%edx, %%edx");
                emit_asm("div%c %s", is_64 ? 'q' : 'l', di);
            } else {
                emit_asm(is_64 ? "cqo" : "cltd");
                emit_asm("idiv%c %s", is_64 ? 'q' : 'l', di);
            }
            if (in->op == IR_MOD)
                emit_asm("mov%c %s, %s", is_64 ? 'q' : 'l', is_64 ? "%rdx" : "%edx", ax);
            break;
        case IR_EQ: case IR_NE: case IR_LT: case IR_LE:
            emit_asm("cmp%c %s, %s", is_64 ? 'q' : 'l', di, ax);
            if (in->op == IR_EQ)      emit_asm("sete %%al");
            else if (in->op == IR_NE) emit_asm("setne %%al");
            else if (in->op == IR_LT) emit_asm(is_uns ? "setb %%al" : "setl %%al");
            else if (in->op == IR_LE) emit_asm(is_uns ? "setbe %%al" : "setle %%al");
            emit_asm("movzbl %%al, %%eax");
            break;
        default:
            break;
        }
        store_temp_gpr(in->dst, "%rax");
        return;
    }

    case IR_ARG:
        if (in->aux < *pending_arg_cap)
            pending_args[in->aux] = in->src1;
        return;

    case IR_CALL: {
        int gp = 0, fp = 0;
        int stack_args = 0;

        for (int i = 0; i < in->aux; i++) {
            if (is_flonum(pending_args[i].ty)) {
                if (fp++ >= 8) stack_args++;
            } else {
                if (gp++ >= 6) stack_args++;
            }
        }

        // Maintain 16-byte stack alignment before call
        if (stack_args % 2 == 1)
            emit_asm("subq $8, %%rsp");

        // 1. Push stack-spilled arguments right-to-left (beyond 6 GP / 8 XMM)
        for (int i = in->aux - 1; i >= 0; i--) {
            int g_idx = 0, f_idx = 0;
            for (int j = 0; j < i; j++) {
                if (is_flonum(pending_args[j].ty)) f_idx++;
                else g_idx++;
            }
            if (is_flonum(pending_args[i].ty) && f_idx >= 8) {
                load_op_xmm(pending_args[i], 0);
                emit_asm("subq $8, %%rsp");
                emit_asm("movsd %%xmm0, (%%rsp)");
            } else if (!is_flonum(pending_args[i].ty) && g_idx >= 6) {
                load_op_gpr(pending_args[i], "%rax", "%eax");
                emit_asm("pushq %%rax");
            }
        }

        // 2. Push register arguments temporarily so parallel moves never clobber
        //    each other or the function pointer in %rcx/%rdx/%rsi/%r8/%r9
        int reg_gp_count = 0, reg_fp_count = 0;
        for (int i = 0; i < in->aux; i++) {
            if (is_flonum(pending_args[i].ty)) {
                if (reg_fp_count < 8) {
                    load_op_xmm(pending_args[i], 0);
                    emit_asm("subq $8, %%rsp");
                    emit_asm("movsd %%xmm0, (%%rsp)");
                    reg_fp_count++;
                }
            } else {
                if (reg_gp_count < 6) {
                    load_op_gpr(pending_args[i], "%rax", "%eax");
                    emit_asm("pushq %%rax");
                    reg_gp_count++;
                }
            }
        }

        // 3. Pop register arguments in reverse order into their ABI registers
        int pop_gp = reg_gp_count, pop_fp = reg_fp_count;
        for (int i = in->aux - 1; i >= 0; i--) {
            int g_idx = 0, f_idx = 0;
            for (int j = 0; j < i; j++) {
                if (is_flonum(pending_args[j].ty)) f_idx++;
                else g_idx++;
            }
            if (is_flonum(pending_args[i].ty) && f_idx < 8) {
                pop_fp--;
                emit_asm("movsd (%%rsp), %%xmm%d", pop_fp);
                emit_asm("addq $8, %%rsp");
            } else if (!is_flonum(pending_args[i].ty) && g_idx < 6) {
                pop_gp--;
                emit_asm("popq %s", argreg64[pop_gp]);
            }
        }

        // 4. Load target function address AFTER all argument registers are populated
        emit_asm("movb $%d, %%al", reg_fp_count);
        if (in->src1.kind == OP_TEMP && direct_call_fn[in->src1.temp_id] != NULL) {
            Obj *fn = direct_call_fn[in->src1.temp_id];
            const char* sym = obj_symbol(fn);
            if (!fn->is_definition && !fn->is_static)
                emit_asm("call %s@PLT", sym);
            else
                emit_asm("call %s", sym);
        } else {
            load_op_gpr(in->src1, "%r10", "%r10d");
            emit_asm("call *%%r10");
        }
        int cleanup = (stack_args + (stack_args % 2)) * 8;
        if (cleanup > 0)
            emit_asm("addq $%d, %%rsp", cleanup);

        if (in->dst.kind != OP_NONE) {
            if (is_flonum(in->dst.ty))
                store_temp_xmm(in->dst, 0);
            else
                store_temp_gpr(in->dst, "%rax");
        }
        return;
    }

    case IR_RET:
        if (in->src1.kind != OP_NONE) {
            if (is_flonum(in->src1.ty))
                load_op_xmm(in->src1, 0);
            else
                load_op_gpr(in->src1, "%rax", "%eax");
        }
        emit_asm("jmp .L.return.%s", cur_fn->fn_obj->name);
        return;


    case IR_VA_START: {
        // Count registers and stack slots consumed by named parameters
        int gp = 0, fp = 0, stack_named = 0;
        for (Obj *p = cur_fn->fn_obj->params; p; p = p->next) {
            if (is_flonum(p->ty)) {
                if (fp < 8) fp++;
                else stack_named++;
            } else {
                if (gp < 6) gp++;
                else stack_named++;
            }
        }

        // Load ap (64-bit pointer) into %rdi
        int r1 = (in->src1.kind == OP_TEMP) ? temp_reg[in->src1.temp_id] : -1;
        if (r1 >= 0)
            emit_asm("movq %s, %%rdi", alloc_reg64[r1]);
        else
            emit_asm("movq %d(%%rbp), %%rdi", temp_offset(in->src1.temp_id));

        // Load reg_save_area (64-bit pointer) into %rax
        int r2 = (in->src2.kind == OP_TEMP) ? temp_reg[in->src2.temp_id] : -1;
        if (r2 >= 0)
            emit_asm("movq %s, %%rax", alloc_reg64[r2]);
        else
            emit_asm("movq %d(%%rbp), %%rax", temp_offset(in->src2.temp_id));

        emit_asm("movl $%d, 0(%%rdi)", gp * 8);                // ap->gp_offset
        emit_asm("movl $%d, 4(%%rdi)", 48 + fp * 16);          // ap->fp_offset
        emit_asm("leaq %d(%%rbp), %%rdx", 16 + stack_named * 8);
        emit_asm("movq %%rdx, 8(%%rdi)");                      // ap->overflow_arg_area
        emit_asm("movq %%rax, 16(%%rdi)");                     // ap->reg_save_area
        return;
    }

    case IR_VA_ARG: {
        static int va_label_id = 0;
        Type *ty = in->dst.ty;
        int lbl_overflow = va_label_id++;
        int lbl_done = va_label_id++;

        int r_ap = (in->src1.kind == OP_TEMP) ? temp_reg[in->src1.temp_id] : -1;
        if (r_ap >= 0)
            emit_asm("movq %s, %%rdi", alloc_reg64[r_ap]);
        else
            emit_asm("movq %d(%%rbp), %%rdi", temp_offset(in->src1.temp_id));

        if (is_flonum(ty)) {
            // Check fp_offset (offset 4) < 176
            emit_asm("movl 4(%%rdi), %%eax");
            emit_asm("cmpl $176, %%eax");
            emit_asm("jae .L.va_ovf.%d", lbl_overflow);

            // Load from reg_save_area (offset 16) + fp_offset
            emit_asm("movq 16(%%rdi), %%rdx");
            emit_asm("addq %%rax, %%rdx");
            emit_asm("addl $16, %%eax");
            emit_asm("movl %%eax, 4(%%rdi)");
            emit_asm("jmp .L.va_done.%d", lbl_done);

            // Load from overflow_arg_area (offset 8) and advance by 8
            fprintf(out, ".L.va_ovf.%d:\n", lbl_overflow);
            emit_asm("movq 8(%%rdi), %%rdx");
            emit_asm("leaq 8(%%rdx), %%rax");
            emit_asm("movq %%rax, 8(%%rdi)");

            fprintf(out, ".L.va_done.%d:\n", lbl_done);
            if (ty->kind == TY_FLOAT)
                emit_asm("movss (%%rdx), %%xmm0");
            else
                emit_asm("movsd (%%rdx), %%xmm0");
            store_temp_xmm(in->dst, 0);
            return;
        }

        // Integer / pointer argument: check gp_offset (offset 0) < 48
        emit_asm("movl 0(%%rdi), %%eax");
        emit_asm("cmpl $48, %%eax");
        emit_asm("jae .L.va_ovf.%d", lbl_overflow);

        // Load from reg_save_area (offset 16) + gp_offset
        emit_asm("movq 16(%%rdi), %%rdx");
        emit_asm("addq %%rax, %%rdx");
        emit_asm("addl $8, %%eax");
        emit_asm("movl %%eax, 0(%%rdi)");
        emit_asm("jmp .L.va_done.%d", lbl_done);

        // Load from overflow_arg_area (offset 8) and advance by 8
        fprintf(out, ".L.va_ovf.%d:\n", lbl_overflow);
        emit_asm("movq 8(%%rdi), %%rdx");
        emit_asm("leaq 8(%%rdx), %%rax");
        emit_asm("movq %%rax, 8(%%rdi)");

        fprintf(out, ".L.va_done.%d:\n", lbl_done);
        if (ty->size == 1)
            emit_asm("%s (%%rdx), %%eax", ty->is_unsigned ? "movzbl" : "movsbl");
        else if (ty->size == 2)
            emit_asm("%s (%%rdx), %%eax", ty->is_unsigned ? "movzwl" : "movswl");
        else if (ty->size == 4)
            emit_asm("%s (%%rdx), %s", ty->is_unsigned ? "movl" : "movslq",
                     ty->is_unsigned ? "%eax" : "%rax");
        else
            emit_asm("movq (%%rdx), %%rax");
        store_temp_gpr(in->dst, "%rax");
        return;
    }
    }
}


static void store_incoming_params(Obj *fn) {
    int gp = 0, fp = 0;
    for (Obj *p = fn->params; p; p = p->next) {
        if (is_flonum(p->ty)) {
            if (fp < 8) {
                if (p->ty->kind == TY_FLOAT)
                    emit_asm("movss %%xmm%d, %d(%%rbp)", fp++, p->offset);
                else
                    emit_asm("movsd %%xmm%d, %d(%%rbp)", fp++, p->offset);
            }
        } else {
            if (gp < 6) {
                if (p->ty->size == 1)
                    emit_asm("movb %s, %d(%%rbp)", argreg8[gp], p->offset);
                else if (p->ty->size == 2)
                    emit_asm("movw %s, %d(%%rbp)", argreg16[gp], p->offset);
                else if (p->ty->size == 4)
                    emit_asm("movl %s, %d(%%rbp)", argreg32[gp], p->offset);
                else
                    emit_asm("movq %s, %d(%%rbp)", argreg64[gp], p->offset);
                gp++;
            }
        }
    }

    if (fn->va_area) {
        int off = fn->va_area->offset;
        emit_asm("movq %%rdi, %d(%%rbp)", off + 0);
        emit_asm("movq %%rsi, %d(%%rbp)", off + 8);
        emit_asm("movq %%rdx, %d(%%rbp)", off + 16);
        emit_asm("movq %%rcx, %d(%%rbp)", off + 24);
        emit_asm("movq %%r8,  %d(%%rbp)", off + 32);
        emit_asm("movq %%r9,  %d(%%rbp)", off + 40);
        emit_asm("movsd %%xmm0, %d(%%rbp)", off + 48);
        emit_asm("movsd %%xmm1, %d(%%rbp)", off + 64);
        emit_asm("movsd %%xmm2, %d(%%rbp)", off + 80);
        emit_asm("movsd %%xmm3, %d(%%rbp)", off + 96);
        emit_asm("movsd %%xmm4, %d(%%rbp)", off + 112);
        emit_asm("movsd %%xmm5, %d(%%rbp)", off + 128);
        emit_asm("movsd %%xmm6, %d(%%rbp)", off + 144);
        emit_asm("movsd %%xmm7, %d(%%rbp)", off + 160);
    }
}


static int cmp_interval_start(const void *a, const void *b) {
    return ((const LiveInterval *)a)->start - ((const LiveInterval *)b)->start;
}

static void allocate_registers(IRFunc *fn) {
    int cap = fn->temp_count > 0 ? fn->temp_count : 1;
    temp_reg = malloc(cap * sizeof(int));
    for (int i = 0; i < cap; i++)
        temp_reg[i] = -1;
    memset(callee_reg_used, 0, sizeof(callee_reg_used));

    // 1. Number all instructions and record label positions
    int inst_count = 0;
    for (IRInst *in = fn->head; in; in = in->next)
        inst_count++;

    IRInst **insts = malloc((inst_count > 0 ? inst_count : 1) * sizeof(IRInst *));
    int idx = 0;
    for (IRInst *in = fn->head; in; in = in->next)
        insts[idx++] = in;

    // 2. Compute [start, end] live intervals for every active, non-folded temp
    LiveInterval *intervals = calloc(cap, sizeof(LiveInterval));
    for (int i = 0; i < cap; i++) {
        intervals[i].temp_id = i;
        intervals[i].start = -1;
        intervals[i].end = -1;
    }

    for (int i = 0; i < inst_count; i++) {
        IRInst *in = insts[i];
        if (in->op == IR_ADDR_LOCAL && in->dst.kind == OP_TEMP &&
            direct_local_var[in->dst.temp_id] != NULL) {
            continue;
        }
        if (in->op == IR_ADDR_GLOBAL && in->dst.kind == OP_TEMP &&
            direct_call_fn[in->dst.temp_id] != NULL) {
            continue;
        }

        Operand ops[3] = { in->dst, in->src1, in->src2 };
        for (int k = 0; k < 3; k++) {
            if (ops[k].kind != OP_TEMP) continue;
            int id = ops[k].temp_id;
            if (direct_local_var[id] != NULL || direct_call_fn[id] != NULL) continue;
            if (intervals[id].start == -1)
                intervals[id].start = i;
            if (i > intervals[id].end)
                intervals[id].end = i;
            if (is_flonum(ops[k].ty))
                intervals[id].is_float = true;
        }
    }

    // 3. Extend live intervals only for temporaries defined BEFORE the loop header (start < j)
    //    and used inside the loop body (end >= j).
    for (int i = 0; i < inst_count; i++) {
        IRInst *in = insts[i];
        if (in->op == IR_JMP || in->op == IR_JZ || in->op == IR_JNZ) {
            const char *target = (in->op == IR_JMP) ? in->src1.label : in->src2.label;
            for (int j = 0; j < i; j++) {
                if (insts[j]->op == IR_LABEL && strcmp(insts[j]->src1.label, target) == 0) {
                    for (int t = 0; t < cap; t++) {
                        if (intervals[t].start != -1 &&
                            intervals[t].start < j && intervals[t].end >= j &&
                            intervals[t].end < i) {
                            intervals[t].end = i;
                        }
                    }
                    break;
                }
            }
        }
    }

    // 4. Mark intervals that strictly cross an IR_CALL
    for (int i = 0; i < inst_count; i++) {
        IROp op = insts[i]->op;
        if (op == IR_CALL || op == IR_MEMZERO || op == IR_MEMCPY ||
            op == IR_VA_START || op == IR_VA_ARG) {
            for (int t = 0; t < cap; t++) {
                if (intervals[t].start != -1 &&
                    intervals[t].start < i && intervals[t].end > i) {
                    intervals[t].crosses_call = true;
                }
            }
        }
    }

    // 5. Collect active GP intervals and sort by start point
    LiveInterval *active_list = malloc(cap * sizeof(LiveInterval));
    int n_intervals = 0;
    for (int t = 0; t < cap; t++) {
        if (intervals[t].start != -1 && !intervals[t].is_float)
            active_list[n_intervals++] = intervals[t];
    }
    qsort(active_list, n_intervals, sizeof(LiveInterval), cmp_interval_start);

    // 6. Linear scan assignment
    int reg_end[NUM_ALLOC_REGS];
    for (int r = 0; r < NUM_ALLOC_REGS; r++)
        reg_end[r] = -1;

    for (int i = 0; i < n_intervals; i++) {
        LiveInterval iv = active_list[i];

        // Expire finished intervals
        for (int r = 0; r < NUM_ALLOC_REGS; r++) {
            if (reg_end[r] != -1 && reg_end[r] < iv.start)
                reg_end[r] = -1;
        }

        // Choose first free register (callee-saved only if crossing a call or scratch full)
        int chosen = -1;
        if (!iv.crosses_call) {
            for (int r = 0; r < FIRST_CALLEE_SAVED; r++) {
                if (reg_end[r] == -1) { chosen = r; break; }
            }
        }
        if (chosen == -1) {
            for (int r = FIRST_CALLEE_SAVED; r < NUM_ALLOC_REGS; r++) {
                if (reg_end[r] == -1) { chosen = r; break; }
            }
        }

        if (chosen != -1) {
            reg_end[chosen] = iv.end;
            temp_reg[iv.temp_id] = chosen;
            if (chosen >= FIRST_CALLEE_SAVED)
                callee_reg_used[chosen] = true;
        }
        // Otherwise temp_reg[iv.temp_id] stays -1 (spilled to stack slot)
    }

    // 7. Re-compact stack slots so only spilled GP temps and float temps occupy stack space
    active_temp_count = 0;
    for (int t = 0; t < cap; t++) {
        if (intervals[t].start != -1 && temp_reg[t] == -1)
            temp_slot_map[t] = active_temp_count++;
        else
            temp_slot_map[t] = -1;
    }

    free(insts);
    free(intervals);
    free(active_list);
}

static void emit_data(Obj *globals) {
    for (Obj *var = globals; var; var = var->next) {
        if (var->is_function || !var->is_definition)
            continue;

        const char* sym = obj_symbol(var);
        if (!var->is_static)
            fprintf(out, "  .globl %s\n", sym);

        int align = var->align > 0 ? var->align : 1;

        if (var->init_data) {
            if (var->is_rodata)
                fprintf(out, "  .section .rodata\n");
            else
                fprintf(out, "  .data\n");

            fprintf(out, "  .align %d\n", align);
            fprintf(out, "%s:\n", var->name);

            Relocation *rel = var->rel;
            int pos = 0;
            while (pos < var->ty->size) {
                if (rel && rel->offset == pos) {
                    fprintf(out, "  .quad %s%+ld\n", rel->label, rel->addend);
                    rel = rel->next;
                    pos += 8;
                } else {
                    fprintf(out, "  .byte %d\n", (unsigned char)var->init_data[pos++]);
                }
            }
            continue;
        }

        fprintf(out, "  .bss\n");
        fprintf(out, "  .align %d\n", align);
        fprintf(out, "%s:\n", sym);
        fprintf(out, "  .zero %d\n", var->ty->size);
    }
}

void codegen_x86(Obj *globals, IRFunc *ir_list, FILE *output) {
    out = output;

    // 1. Emit global variables (.data / .bss)
    emit_data(globals);

    // 2. Emit functions (.text)
    fprintf(out, "  .text\n");
    Operand pending_args[64];
    int pending_cap = 64;

    for (IRFunc *fn = ir_list; fn; fn = fn->next) {
        cur_fn = fn;
        Obj *obj = fn->fn_obj;

        build_temp_slot_map(fn);
        allocate_registers(fn);

        const char* fn_sym = obj_symbol(obj);

        if (!obj->is_static)
            fprintf(out, "  .globl %s\n", fn_sym);
        fprintf(out, "%s:\n", fn_sym);

        int max_align = 16;
        for (Obj *var = obj->locals; var; var = var->next) {
            if (var->align > max_align)
                max_align = var->align;
        }

        // Save used callee-saved registers
        int saved_count = 0;
        for (int r = FIRST_CALLEE_SAVED; r < NUM_ALLOC_REGS; r++) {
            if (callee_reg_used[r])
                saved_count++;
        }
        int saved_bytes = saved_count * 8;

        // Ensure (%rsp + saved_bytes + total_frame) stays aligned to max_align
        int raw_frame = obj->stack_size + active_temp_count * 8;
        int total_frame = align_to(raw_frame + saved_bytes, max_align) - saved_bytes;
        if (total_frame < 0) total_frame = 0;

        // Prologue
        emit_asm("pushq %%rbp");
        emit_asm("movq %%rsp, %%rbp");
        for (int r = FIRST_CALLEE_SAVED; r < NUM_ALLOC_REGS; r++) {
            if (callee_reg_used[r])
                emit_asm("pushq %s", alloc_reg64[r]);
        }
        if (total_frame > 0)
            emit_asm("subq $%d, %%rsp", total_frame);
        if (max_align > 16)
            emit_asm("andq $-%d, %%rsp", max_align);

        store_incoming_params(obj);

        for (IRInst *in = fn->head; in; in = in->next)
            gen_ir_inst(in, pending_args, &pending_cap);

        // Epilogue
        fprintf(out, ".L.return.%s:\n", obj->name);
        if (max_align > 16) {
            emit_asm("leaq -%d(%%rbp), %%rsp", saved_bytes);
        } else if (total_frame > 0) {
            emit_asm("addq $%d, %%rsp", total_frame);
        }
        for (int r = NUM_ALLOC_REGS - 1; r >= FIRST_CALLEE_SAVED; r--) {
            if (callee_reg_used[r])
                emit_asm("popq %s", alloc_reg64[r]);
        }
        emit_asm("popq %%rbp");
        emit_asm("ret\n");

        free(temp_slot_map);
        temp_slot_map = NULL;
        free(direct_local_var);
        direct_local_var = NULL;
        free(temp_reg);
        temp_reg = NULL;
        free(direct_call_fn);
        direct_call_fn = NULL;
    }
}