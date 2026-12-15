#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdarg.h>
#include <assert.h>
#include <stdlib.h>
#include <string.h>


#include "parser.h"
#include "ir.h"
#include "opt.h"

#define NUM_ALLOC_REGS 9
#define FIRST_CALLEE_SAVED 4

static FILE *out;
static IRFunc *cur_fn;

static const char *argreg8[]  = {"%dil", "%sil", "%dl", "%cl", "%r8b", "%r9b"};
static const char *argreg16[] = {"%di",  "%si",  "%dx", "%cx", "%r8w", "%r9w"};
static const char *argreg32[] = {"%edi", "%esi", "%edx", "%ecx", "%r8d", "%r9d"};
static const char *argreg64[] = {"%rdi", "%rsi", "%rdx", "%rcx", "%r8", "%r9"};


static const char *alloc_reg64[NUM_ALLOC_REGS] = {
    "%r8", "%r9", "%r10", "%r11",      // 0..4: caller-saved (safe from %rax/%rcx/%rdx/%rdi)
    "%rbx", "%r12", "%r13", "%r14", "%r15"     // 5..9: callee-saved
};

static const char *alloc_reg32[NUM_ALLOC_REGS] = {
    "%r8d", "%r9d", "%r10d", "%r11d",
    "%ebx", "%r12d", "%r13d", "%r14d", "%r15d"
};

static const char *alloc_reg16[NUM_ALLOC_REGS] = {
    "%r8w", "%r9w", "%r10w", "%r11w",
    "%bx", "%r12w", "%r13w", "%r14w", "%r15w"
};

static const char *alloc_reg8[NUM_ALLOC_REGS] = {
    "%r8b", "%r9b", "%r10b", "%r11b",
    "%bl", "%r12b", "%r13b", "%r14b", "%r15b"
};


static int *temp_slot_map;
static int *temp_use_count;
static Type **temp_ty;
static Obj **direct_local_var; // Non-NULL if temp_id is an IR_ADDR_LOCAL used ONLY in LOAD/STORE
static Obj **direct_call_fn;
static int active_temp_count;
static int saved_reg_bytes;
static bool *is_struct_buf;
static IRInst **temp_def_inst;

static int *temp_reg;                        // -1 if spilled to stack, else 0..9
static bool callee_reg_used[NUM_ALLOC_REGS]; // Tracks which callee-saved regs need push/pop

static IROp cur_ir_op;

typedef struct {
    int temp_id;
    int start;
    int end;
    bool crosses_call;
    bool is_float;
} LiveInterval;

typedef struct {
    bool folded;
    Operand *base;
    bool has_index;
    Operand *index;
    int scale;      // 1, 2, 4, or 8
    int64_t disp;
    IRInst *def1;   // Outer address def (e.g., base + scaled_idx or base + disp)
    IRInst *def2;   // Inner def if chained (e.g., index * scale or base + disp)
    IRInst *def3;   // Third def if 3-step chain (e.g., (&s->arr)[i].field)
} AddrMode;

static bool is_valid_scale(int64_t s) {
    return s == 1 || s == 2 || s == 4 || s == 8;
}
// Verify that `def` reaches `use` in the same basic block without redefining `t1` or `t2`.
static bool inst_reaches_cleanly(IRInst *def, IRInst *use, int t1, int t2) {
    if (!def || !use)
        return false;
    for (IRInst *cur = def->next; cur != use; cur = cur->next) {
        if (!cur)
            return false;
        if (cur->op == IR_LABEL || cur->op == IR_JMP || cur->op == IR_JZ ||
            cur->op == IR_JNZ || cur->op == IR_CALL)
            return false;
        if (cur->dst.kind == OP_TEMP) {
            int d = cur->dst.temp_id;
            if ((t1 >= 0 && d == t1) || (t2 >= 0 && d == t2))
                return false;
        }
    }
    return true;
}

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

static bool is_aggregate(Type *ty) {
    return ty && (ty->kind == TY_STRUCT || ty->kind == TY_UNION);
}

static bool is_mem_struct(Type *ty) {
    return is_aggregate(ty) && ty->size > 16;
}

static int temp_qwords(int temp_id) {
    if (is_struct_buf[temp_id] && temp_ty[temp_id] && temp_ty[temp_id]->size > 8)
        return (temp_ty[temp_id]->size + 7) / 8;
    return 1;
}

static void record_temp_type(Operand op) {
    if (op.kind == OP_TEMP && op.ty && !temp_ty[op.temp_id])
        temp_ty[op.temp_id] = op.ty;
}

static bool is_imm32(int64_t val) {
    return val >= INT32_MIN && val <= INT32_MAX;
}

static void build_temp_slot_map(IRFunc *fn, bool enable_direct_memory) {
    int cap = fn->temp_count > 0 ? fn->temp_count : 1;
    temp_slot_map = malloc(cap * sizeof(int));
    temp_use_count = calloc(cap, sizeof(int));
    temp_ty = calloc(cap, sizeof(Type *));
    direct_local_var = calloc(cap, sizeof(Obj *));
    direct_call_fn = calloc(cap, sizeof(Obj *));
    is_struct_buf = calloc(cap, sizeof(bool));
    temp_def_inst = calloc(cap, sizeof(IRInst *));
    bool *multi_def = calloc(cap, sizeof(bool));

    for (int i = 0; i < cap; i++)
        temp_slot_map[i] = -1;

    // 1. Record candidate direct local addresses, direct call targets, and temp types
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->dst.kind == OP_TEMP) {
            int id = in->dst.temp_id;
            if (multi_def[id] || temp_def_inst[id] != NULL) {
                multi_def[id] = true;
                temp_def_inst[id] = NULL;
            } else {
                temp_def_inst[id] = in;
            }
        }

        record_temp_type(in->dst);
        record_temp_type(in->src1);
        record_temp_type(in->src2);
        if (in->op == IR_CALL && in->dst.kind == OP_TEMP) {
            Type* rt = in->ret_ty ? in->ret_ty : in->dst.ty;
            if (is_aggregate(rt)) {
                temp_ty[in->dst.temp_id] = rt;
                is_struct_buf[in->dst.temp_id] = true;
            }
        }

        if (enable_direct_memory && in->op == IR_ADDR_LOCAL && in->dst.kind == OP_TEMP) {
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
                    temp_use_count[in->src1.temp_id]++;
            }
            continue;
        }

        if (in->op == IR_STORE) {
            if (in->src1.kind == OP_TEMP) {
                direct_call_fn[in->src1.temp_id] = NULL;
                if (!direct_local_var[in->src1.temp_id])
                    temp_use_count[in->src1.temp_id]++;
            }
            if (in->src2.kind == OP_TEMP) {
                direct_local_var[in->src2.temp_id] = NULL;
                direct_call_fn[in->src2.temp_id] = NULL;
                temp_use_count[in->src2.temp_id]++;
            }
            continue;
        }

        if (in->op == IR_CALL) {
            if (in->src1.kind == OP_TEMP) {
                direct_local_var[in->src1.temp_id] = NULL;
                if (!direct_call_fn[in->src1.temp_id])
                    temp_use_count[in->src1.temp_id]++;
            }
            continue;
        }

        if (in->op == IR_MEMCPY && in->dst.kind == OP_TEMP) {
            direct_local_var[in->dst.temp_id] = NULL;
            direct_call_fn[in->dst.temp_id] = NULL;
            temp_use_count[in->dst.temp_id]++;
        }

        Operand srcs[2] = { in->src1, in->src2 };
        for (int i = 0; i < 2; i++) {
            if (srcs[i].kind == OP_TEMP) {
                direct_local_var[srcs[i].temp_id] = NULL;
                direct_call_fn[srcs[i].temp_id] = NULL;
                temp_use_count[srcs[i].temp_id]++;
            }
        }
    }

    // 3. Allocate multi-qword stack slots for remaining temporaries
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
                    ((!direct_local_var[id] && !direct_call_fn[id]) || temp_use_count[id] > 0)) {
                    int qw = temp_qwords(id);
                    active_temp_count += qw;
                    temp_slot_map[id] = active_temp_count - 1;
                }
            }
        }
    }

    free(multi_def);
}

// Stack offset for virtual temporary tN (placed below C local variables)
static int temp_offset(int temp_id) {
    int slot = temp_slot_map[temp_id];
    assert(slot >= 0 && "referencing unmapped virtual temporary");
    return -(saved_reg_bytes + cur_fn->fn_obj->stack_size + (slot + 1) * 8);
}

// Load an integer/pointer Operand into a 64-bit general-purpose register
static void load_op_gpr(Operand op, const char *reg64, const char *reg32) {
    if (op.kind == OP_IMM) {
        if (op.ival >= 0 && op.ival <= UINT32_MAX)
            emit_asm("movl $%u, %s", (uint32_t)op.ival, reg32);
        else if (is_imm32(op.ival))
            emit_asm("movq $%lld, %s", (long long)op.ival, reg64);
        else
            emit_asm("movabsq $%lld, %s", (long long)op.ival, reg64);
        return;
    }
    if (op.kind == OP_FIMM) {
        if (op.ty && op.ty->kind == TY_FLOAT) {
            float f = (float)op.fval;
            uint32_t bits = 0;
            memcpy(&bits, &f, 4);
            emit_asm("movl $%u, %s", bits, reg32);
        } else {
            double d = (double)op.fval;
            uint64_t bits = 0;
            memcpy(&bits, &d, 8);
            emit_asm("movabsq $%llu, %s", (unsigned long long)bits, reg64);
        }
        return;
    }
    if (op.kind == OP_VAR) {
        if (is_aggregate(op.ty)) {
            emit_asm("leaq %d(%%rbp), %s", op.var->offset, reg64);
            return;
        }
        int sz = op.ty ? op.ty->size : 8;
        bool uns = op.ty ? op.ty->is_unsigned : false;
        int off = op.var->offset;
        if (sz == 1)
            emit_asm("%s %d(%%rbp), %s", uns ? "movzbl" : "movsbl", off, reg32);
        else if (sz == 2)
            emit_asm("%s %d(%%rbp), %s", uns ? "movzwl" : "movswl", off, reg32);
        else if (sz == 4)
            emit_asm("%s %d(%%rbp), %s", uns ? "movl" : "movslq", off, uns ? reg32 : reg64);
        else
            emit_asm("movq %d(%%rbp), %s", off, reg64);
        return;
    }
    if (op.kind != OP_TEMP) {
        fprintf(stderr, "load_op_gpr: unexpected op.kind=%d at ir_op=%d in %s\n",
                op.kind, cur_ir_op, cur_fn && cur_fn->fn_obj ? cur_fn->fn_obj->name : "?");
        assert(op.kind == OP_TEMP);
    }

    if (is_struct_buf[op.temp_id]) {
        emit_asm("leaq %d(%%rbp), %s", temp_offset(op.temp_id), reg64);
        return;
    }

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

// Check if `op` is a single-use temp defined as `index * scale` (scale in {1,2,4,8})
// or `index << shift` (shift in {0,1,2,3}) on a 64-bit integer index.
static bool match_scaled_index(Operand op, Operand **index_out, int *scale_out, IRInst **def_out) {
    if (op.kind != OP_TEMP || !temp_def_inst || !temp_use_count)
        return false;
    if (temp_use_count[op.temp_id] != 1)
        return false;

    IRInst *def = temp_def_inst[op.temp_id];
    if (!def || (def->src1.ty && def->src1.ty->size != 8))
        return false;

    int scale = 0;
    if (def->op == IR_MUL && def->src2.kind == OP_IMM && is_valid_scale(def->src2.ival)) {
        scale = (int)def->src2.ival;
    } else if (def->op == IR_SHL && def->src2.kind == OP_IMM &&
               def->src2.ival >= 0 && def->src2.ival <= 3) {
        scale = 1 << (int)def->src2.ival;
    } else {
        return false;
    }

    *index_out = &def->src1;
    *scale_out = scale;
    *def_out   = def;
    return true;
}

// Check if `op` is a single-use temp defined as `base + imm32` or `base - imm32`.
static bool match_base_disp(Operand op, Operand **base_out, int64_t *disp_out, IRInst **def_out) {
    if (op.kind != OP_TEMP || !temp_def_inst || !temp_use_count)
        return false;
    if (temp_use_count[op.temp_id] != 1)
        return false;

    IRInst *def = temp_def_inst[op.temp_id];
    if (!def || (def->op != IR_ADD && def->op != IR_SUB))
        return false;
    if (def->src2.kind != OP_IMM || !is_imm32(def->src2.ival))
        return false;
    if (def->src1.ty && def->src1.ty->size != 8)
        return false;

    int64_t d = (def->op == IR_ADD) ? def->src2.ival : -def->src2.ival;
    if (!is_imm32(d))
        return false;

    *base_out = &def->src1;
    *disp_out = d;
    *def_out  = def;
    return true;
}

static bool match_addr_mode(Operand addr_op, IRInst *use_inst, AddrMode *out) {
    memset(out, 0, sizeof(*out));
    if (addr_op.kind != OP_TEMP || !temp_def_inst || !temp_use_count)
        return false;
    if (temp_use_count[addr_op.temp_id] != 1)
        return false;

    IRInst *def = temp_def_inst[addr_op.temp_id];
    if (!def || (def->src1.ty && def->src1.ty->size != 8))
        return false;

    // Case 1: addr = base + imm32 or base - imm32
    if ((def->op == IR_ADD || def->op == IR_SUB) &&
        def->src2.kind == OP_IMM && is_imm32(def->src2.ival)) {
        int64_t d = (def->op == IR_ADD) ? def->src2.ival : -def->src2.ival;
        if (!is_imm32(d))
            return false;

        // Subcase 1a: `def->src1` is `base0 + index * scale` (e.g., arr[i].field)
        AddrMode inner;
        if (match_addr_mode(def->src1, def, &inner) && inner.has_index &&
            !inner.def3 && is_imm32(d + inner.disp)) {
            int t_base = (inner.base && inner.base->kind == OP_TEMP) ? inner.base->temp_id : -1;
            int t_idx  = (inner.index && inner.index->kind == OP_TEMP) ? inner.index->temp_id : -1;
            if (inst_reaches_cleanly(def, use_inst, t_base, t_idx) &&
                inst_reaches_cleanly(inner.def1, use_inst, t_base, t_idx) &&
                (!inner.def2 || inst_reaches_cleanly(inner.def2, use_inst, t_base, t_idx))) {
                *out = inner;
                out->disp = d + inner.disp;
                out->def3 = inner.def2;
                out->def2 = inner.def1;
                out->def1 = def;
                return true;
            }
        }

        // Subcase 1b: `def->src1` is `base0 + disp0` (e.g., nested struct member in->dst.ty)
        Operand *base0 = NULL;
        int64_t disp0 = 0;
        IRInst *def0 = NULL;
        if (match_base_disp(def->src1, &base0, &disp0, &def0) && is_imm32(d + disp0)) {
            int t_base0 = (base0->kind == OP_TEMP) ? base0->temp_id : -1;
            if (inst_reaches_cleanly(def0, use_inst, t_base0, -1) &&
                inst_reaches_cleanly(def, use_inst, t_base0, -1)) {
                out->folded = true;
                out->base   = base0;
                out->disp   = d + disp0;
                out->def1   = def;
                out->def2   = def0;
                return true;
            }
        }

        int t_base = (def->src1.kind == OP_TEMP) ? def->src1.temp_id : -1;
        if (!inst_reaches_cleanly(def, use_inst, t_base, -1))
            return false;

        out->folded = true;
        out->base   = &def->src1;
        out->disp   = d;
        out->def1   = def;
        return true;
    }
    // Case 2: addr = base + (index * scale)  OR  (index * scale) + base
    if (def->op == IR_ADD) {
        Operand *base_cand = NULL;
        Operand *idx_cand  = NULL;
        int scale = 0;
        IRInst *scale_def = NULL;

        if (match_scaled_index(def->src2, &idx_cand, &scale, &scale_def)) {
            base_cand = &def->src1;
        } else if (match_scaled_index(def->src1, &idx_cand, &scale, &scale_def)) {
            base_cand = &def->src2;
        } else {
            return false;
        }

        // Also check if `base_cand` is `base0 + disp32` (e.g., (&s->arr)[i])
        Operand *final_base = base_cand;
        int64_t disp = 0;
        IRInst *disp_def = NULL;
        match_base_disp(*base_cand, &final_base, &disp, &disp_def);

        int t_base = (final_base->kind == OP_TEMP) ? final_base->temp_id : -1;
        int t_idx  = (idx_cand->kind == OP_TEMP)   ? idx_cand->temp_id   : -1;

        if (!inst_reaches_cleanly(def, use_inst, t_base, t_idx))
            return false;
        if (!inst_reaches_cleanly(scale_def, use_inst, t_base, t_idx))
            return false;
        if (disp_def && !inst_reaches_cleanly(disp_def, use_inst, t_base, t_idx))
            return false;

        out->folded    = true;
        out->base      = final_base;
        out->has_index = true;
        out->index     = idx_cand;
        out->scale     = scale;
        out->disp      = disp;
        out->def1      = def;
        out->def2      = scale_def;
        out->def3      = disp_def;
        return true;
    }

    return false;
}

static void format_addr_mode(IRInst *use_inst, Operand addr_op,
                             const char *base64, const char *base32,
                             const char *idx64, const char *idx32,
                             char *mem_out, size_t mem_sz) {
    AddrMode am;
    if (match_addr_mode(addr_op, use_inst, &am) && am.base) {
        load_op_gpr(*am.base, base64, base32);
        if (am.has_index && am.index) {
            load_op_gpr(*am.index, idx64, idx32);
            if (am.disp != 0)
                snprintf(mem_out, mem_sz, "%lld(%s,%s,%d)",
                         (long long)am.disp, base64, idx64, am.scale);
            else
                snprintf(mem_out, mem_sz, "(%s,%s,%d)",
                         base64, idx64, am.scale);
        } else {
            if (am.disp != 0)
                snprintf(mem_out, mem_sz, "%lld(%s)", (long long)am.disp, base64);
            else
                snprintf(mem_out, mem_sz, "(%s)", base64);
        }
        return;
    }
    load_op_gpr(addr_op, base64, base32);
    snprintf(mem_out, mem_sz, "(%s)", base64);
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

// Classify whether an eightbyte [byte_start, byte_end) of an aggregate is SSE-only (float/double).
// Returns false for INTEGER (or NO_CLASS if empty).
static bool classify_eightbyte_sse(Type *ty, int byte_start, int byte_end, bool *has_field) {
    if (!ty || byte_start >= byte_end)
        return true;

    if (ty->kind == TY_FLOAT || ty->kind == TY_DOUBLE) {
        *has_field = true;
        return true;
    }
    if (ty->kind == TY_ARRAY) {
        int elem_sz = ty->base->size;
        if (elem_sz == 0) return true;
        int first = byte_start / elem_sz;
        int last  = (byte_end - 1) / elem_sz;
        if (last >= ty->array_len) last = ty->array_len - 1;
        for (int i = first; i <= last; i++) {
            int sub_start = byte_start - i * elem_sz;
            int sub_end   = byte_end - i * elem_sz;
            if (sub_start < 0) sub_start = 0;
            if (sub_end > elem_sz) sub_end = elem_sz;
            if (!classify_eightbyte_sse(ty->base, sub_start, sub_end, has_field))
                return false;
        }
        return true;
    }
    if (ty->kind == TY_STRUCT || ty->kind == TY_UNION) {
        for (Member *m = ty->members; m; m = m->next) {
            if (m->is_bitfield && m->bit_width == 0)
                continue;
            int m_start = m->offset;
            int m_end   = m->offset + m->ty->size;
            if (m_end <= byte_start || m_start >= byte_end)
                continue;
            int sub_start = (byte_start > m_start) ? (byte_start - m_start) : 0;
            int sub_end   = (byte_end < m_end) ? (byte_end - m_start) : m->ty->size;
            if (!classify_eightbyte_sse(m->ty, sub_start, sub_end, has_field))
                return false;
        }
        return true;
    }

    *has_field = true;
    return false;
}

static bool eightbyte_is_sse(Type *ty, int qw_idx) {
    bool has_field = false;
    int start = qw_idx * 8;
    int end   = start + 8;
    if (end > ty->size) end = ty->size;
    return classify_eightbyte_sse(ty, start, end, &has_field) && has_field;
}

static bool can_fuse_cmp_branch(IRInst *in) {
    if (!in || !in->next || !temp_use_count)
        return false;
    if (in->op != IR_EQ && in->op != IR_NE && in->op != IR_LT && in->op != IR_LE)
        return false;
    if (in->next->op != IR_JZ && in->next->op != IR_JNZ)
        return false;
    if (in->dst.kind != OP_TEMP || temp_use_count[in->dst.temp_id] != 1)
        return false;
    if (in->next->src1.kind != OP_TEMP || in->next->src1.temp_id != in->dst.temp_id)
        return false;
    if (is_flonum(in->src1.ty) && (in->op == IR_EQ || in->op == IR_NE))
        return false;
    return true;
}

static bool is_folded_addr_inst(IRInst *in) {
    if (!in || in->dst.kind != OP_TEMP || !temp_use_count || temp_use_count[in->dst.temp_id] != 1)
        return false;
    if (in->op != IR_ADD && in->op != IR_SUB && in->op != IR_MUL && in->op != IR_SHL)
        return false;

    // Walk forward through single-use address chain to find the terminal IR_LOAD / IR_STORE
    IRInst *cur = in;
    int id = in->dst.temp_id;
    while (cur) {
        IRInst *next_use = NULL;
        for (IRInst *scan = cur->next; scan; scan = scan->next) {
            if ((scan->op == IR_LOAD || scan->op == IR_STORE) &&
                scan->src1.kind == OP_TEMP && scan->src1.temp_id == id) {
                AddrMode am;
                if (!match_addr_mode(scan->src1, scan, &am))
                    return false;
                return (in == am.def1 || in == am.def2 || in == am.def3);
            }
            if ((scan->src1.kind == OP_TEMP && scan->src1.temp_id == id) ||
                (scan->src2.kind == OP_TEMP && scan->src2.temp_id == id) ||
                (scan->dst.kind  == OP_TEMP && scan->dst.temp_id  == id)) {
                next_use = scan;
                break;
            }
        }
        if (!next_use)
            return false;
        if ((next_use->op == IR_ADD || next_use->op == IR_SUB) &&
            next_use->dst.kind == OP_TEMP && temp_use_count[next_use->dst.temp_id] == 1) {
            cur = next_use;
            id = next_use->dst.temp_id;
            continue;
        }
        return false;
    }
    return false;
}

static IRInst *gen_ir_inst(IRInst *in, Operand *pending_args, int *pending_arg_cap) {
    cur_ir_op = in->op;
    switch (in->op) {
    case IR_LABEL:
        fprintf(out, "%s:\n", in->src1.label);
        return in;

    case IR_JMP:
        if (in->next && in->next->op == IR_LABEL &&
        strcmp(in->src1.label, in->next->src1.label) == 0) {
            return in;
        }
        emit_asm("jmp %s", in->src1.label);
        return in;

    case IR_JZ:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("cmpq $0, %%rax");
        emit_asm("je %s", in->src2.label);
        return in;

    case IR_JNZ:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("cmpq $0, %%rax");
        emit_asm("jne %s", in->src2.label);
        return in;

    case IR_IMM:
        if (in->src1.ival >= 0 && in->src1.ival <= UINT32_MAX)
            emit_asm("movl $%u, %%eax", (uint32_t)in->src1.ival);
        else if (is_imm32(in->src1.ival))
            emit_asm("movq $%lld, %%rax", (long long)in->src1.ival);
        else
            emit_asm("movabsq $%lld, %%rax", (long long)in->src1.ival);
        store_temp_gpr(in->dst, "%rax");
        return in;

    case IR_FIMM:
        load_op_xmm(in->src1, 0);
        store_temp_xmm(in->dst, 0);
        return in;

    case IR_MOV:
        if (is_flonum(in->dst.ty)) {
            load_op_xmm(in->src1, 0);
            store_temp_xmm(in->dst, 0);
        } else {
            load_op_gpr(in->src1, "%rax", "%eax");
            store_temp_gpr(in->dst, "%rax");
        }
        return in;

    case IR_CAST:
        emit_cast(in->dst, in->src1);
        return in;

    case IR_ADDR_LOCAL:
        if (in->dst.kind == OP_TEMP && direct_local_var[in->dst.temp_id] != NULL)
            return in;
        emit_asm("leaq %d(%%rbp), %%rax", in->src1.var->offset);
        if (in->src1.var->align > 16) {
            emit_asm("addq $%d, %%rax", in->src1.var->align - 1);
            emit_asm("andq $-%d, %%rax", in->src1.var->align);
        }
        store_temp_gpr(in->dst, "%rax");
        return in;

    case IR_ADDR_GLOBAL: {
        // Direct calls emit `call func@PLT` directly without materializing an address
        if (in->dst.kind == OP_TEMP && direct_call_fn[in->dst.temp_id] != NULL)
            return in;

        Obj *var = in->src1.var;
        const char* sym = obj_symbol(var);
        if (!var->is_definition && !var->is_static) {
            // Function pointer to an external symbol (e.g., `void *fp = printf;`)
            emit_asm("movq %s@GOTPCREL(%%rip), %%rax", sym);
        } else {
            emit_asm("leaq %s(%%rip), %%rax", sym);
        }
        store_temp_gpr(in->dst, "%rax");
        return in;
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
                return in;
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
            return in;
        }

        // General pointer dereference
        char mem[64];
        format_addr_mode(in, in->src1, "%rax", "%eax", "%rcx", "%ecx", mem, sizeof(mem));

        if (is_flonum(ty)) {
            if (ty->kind == TY_FLOAT)
                emit_asm("movss %s, %%xmm0", mem);
            else
                emit_asm("movsd %s, %%xmm0", mem);
            store_temp_xmm(in->dst, 0);
            return in;
        }
        if (ty->size == 1)
            emit_asm("%s %s, %%eax", ty->is_unsigned ? "movzbl" : "movsbl", mem);
        else if (ty->size == 2)
            emit_asm("%s %s, %%eax", ty->is_unsigned ? "movzwl" : "movswl", mem);
        else if (ty->size == 4)
            emit_asm("%s %s, %s", ty->is_unsigned ? "movl" : "movslq", mem,
                  ty->is_unsigned ? "%eax" : "%rax");
        else
            emit_asm("movq %s, %%rax", mem);
        store_temp_gpr(in->dst, "%rax");
        return in;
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
                return in;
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
                return in;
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
            return in;
        }

        // General pointer store
        char mem[64];
        format_addr_mode(in, in->src1, "%rdi", "%edi", "%rcx", "%ecx", mem, sizeof(mem));

        if (is_flonum(ty)) {
            load_op_xmm(in->src2, 0);
            if (ty->kind == TY_FLOAT)
                emit_asm("movss %%xmm0, %s", mem);
            else
                emit_asm("movsd %%xmm0, %s", mem);
            return in;
        }
        if (in->src2.kind == OP_IMM && is_imm32(in->src2.ival)) {
            if (ty->size == 1)
                emit_asm("movb $%lld, %s", (long long)(int8_t)in->src2.ival, mem);
            else if (ty->size == 2)
                emit_asm("movw $%lld, %s", (long long)(int16_t)in->src2.ival, mem);
            else if (ty->size == 4)
                emit_asm("movl $%lld, %s", (long long)(int32_t)in->src2.ival, mem);
            else
                emit_asm("movq $%lld, %s", (long long)in->src2.ival, mem);
            return in;
        }
        load_op_gpr(in->src2, "%rax", "%eax");
        if (ty->size == 1)
            emit_asm("movb %%al, %s", mem);
        else if (ty->size == 2)
            emit_asm("movw %%ax, %s", mem);
        else if (ty->size == 4)
            emit_asm("movl %%eax, %s", mem);
        else
            emit_asm("movq %%rax, %s", mem);
        return in;
    }

    case IR_MEMZERO:
        emit_asm("leaq %d(%%rbp), %%rdi", in->src1.var->offset);
        emit_asm("movl $0, %%eax");
        emit_asm("movl $%d, %%ecx", in->src1.var->ty->size);
        emit_asm("rep stosb");
        return in;

    case IR_MEMCPY:
        if (in->dst.kind == OP_VAR)
            emit_asm("leaq %d(%%rbp), %%rdi", in->dst.var->offset);
        else
            load_op_gpr(in->dst, "%rdi", "%edi");

        if (in->src1.kind == OP_VAR)
            emit_asm("leaq %d(%%rbp), %%rsi", in->src1.var->offset);
        else
            load_op_gpr(in->src1, "%rsi", "%esi");

        emit_asm("movl $%d, %%ecx", in->aux);
        emit_asm("rep movsb");
        return in;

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
        return in;

    case IR_BITNOT:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("notq %%rax");
        store_temp_gpr(in->dst, "%rax");
        return in;

    case IR_NOT:
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("cmpq $0, %%rax");
        emit_asm("sete %%al");
        emit_asm("movzbl %%al, %%eax");
        store_temp_gpr(in->dst, "%rax");
        return in;

    case IR_ADD: case IR_SUB: case IR_MUL: case IR_DIV: case IR_MOD:
    case IR_BITAND: case IR_BITOR: case IR_BITXOR:
    case IR_SHL: case IR_SHR:
    case IR_EQ: case IR_NE: case IR_LT: case IR_LE: {
        if (is_folded_addr_inst(in)) return in;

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
                if (can_fuse_cmp_branch(in)) {
                    IRInst *br = in->next;
                    bool on_true = (br->op == IR_JNZ);
                    const char *jcc = NULL;
                    if (in->op == IR_LT) jcc = on_true ? "jb" : "jae";
                    else if (in->op == IR_LE) jcc = on_true ? "jbe" : "ja";
                    emit_asm("%s %s", jcc, br->src2.label);
                    return br;
                }
                if (in->op == IR_EQ)      emit_asm("sete %%al");
                else if (in->op == IR_NE) emit_asm("setne %%al");
                else if (in->op == IR_LT) emit_asm("setb %%al");
                else if (in->op == IR_LE) emit_asm("setbe %%al");
                emit_asm("movzbl %%al, %%eax");
                store_temp_gpr(in->dst, "%rax");
                return in;
            default:
                break;
            }
            store_temp_xmm(in->dst, 0);
            return in;
        }

        // Integer & pointer binary operations
        bool is_64 = (in->src1.ty && in->src1.ty->size == 8);
        bool is_uns = (in->src1.ty && in->src1.ty->is_unsigned);
        char sz_sfx = is_64 ? 'q' : 'l';
        const char *ax = is_64 ? "%rax" : "%eax";
        const char *di = is_64 ? "%rdi" : "%edi";


        // Fast path A: src2 is an imm32
        if (in->src2.kind == OP_IMM && (in->op == IR_SHL || in->op == IR_SHR || is_imm32(in->src2.ival))) {
            int64_t imm = in->src2.ival;
            load_op_gpr(in->src1, "%rax", "%eax");

            switch (in->op) {
            case IR_ADD:    emit_asm("add%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
            case IR_SUB:    emit_asm("sub%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
            case IR_MUL:    emit_asm("imul%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
            case IR_BITAND: emit_asm("and%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
            case IR_BITOR:  emit_asm("or%c $%lld, %s",  sz_sfx, (long long)imm, ax); break;
            case IR_BITXOR: emit_asm("xor%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
            case IR_SHL:    emit_asm("shl%c $%d, %s", sz_sfx, (int)(imm & (is_64 ? 63 : 31)), ax); break;
            case IR_SHR:    emit_asm("%s%c $%d, %s", is_uns ? "shr" : "sar", sz_sfx, (int)(imm & (is_64 ? 63 : 31)), ax); break;
            case IR_EQ: case IR_NE: case IR_LT: case IR_LE:
                emit_asm("cmp%c $%lld, %s", sz_sfx, (long long)imm, ax);
                if (can_fuse_cmp_branch(in)) {
                    IRInst *br = in->next;
                    bool on_true = (br->op == IR_JNZ);
                    const char *jcc = NULL;
                    switch (in->op) {
                    case IR_EQ: jcc = on_true ? "je"  : "jne"; break;
                    case IR_NE: jcc = on_true ? "jne" : "je";  break;
                    case IR_LT: jcc = on_true ? (is_uns ? "jb"  : "jl")  : (is_uns ? "jae" : "jge"); break;
                    case IR_LE: jcc = on_true ? (is_uns ? "jbe" : "jle") : (is_uns ? "ja"  : "jg");  break;
                    default: break;
                    }
                    emit_asm("%s %s", jcc, br->src2.label);
                    return br;
                }
                if (in->op == IR_EQ)      emit_asm("sete %%al");
                else if (in->op == IR_NE) emit_asm("setne %%al");
                else if (in->op == IR_LT) emit_asm(is_uns ? "setb %%al" : "setl %%al");
                else if (in->op == IR_LE) emit_asm(is_uns ? "setbe %%al" : "setle %%al");
                emit_asm("movzbl %%al, %%eax");
                break;
            default:
                goto general_binop;
            }
            store_temp_gpr(in->dst, "%rax");
            return in;
        }

        // Fast path B: src1 is an imm32 (for commutative ops and comparisons like `3 <= x`)
        if (in->src1.kind == OP_IMM && is_imm32(in->src1.ival)) {
            int64_t imm = in->src1.ival;
            if (in->op == IR_ADD || in->op == IR_BITAND || in->op == IR_BITOR || in->op == IR_BITXOR) {
                load_op_gpr(in->src2, "%rax", "%eax");
                switch (in->op) {
                case IR_ADD:    emit_asm("add%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
                case IR_BITAND: emit_asm("and%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
                case IR_BITOR:  emit_asm("or%c $%lld, %s",  sz_sfx, (long long)imm, ax); break;
                case IR_BITXOR: emit_asm("xor%c $%lld, %s", sz_sfx, (long long)imm, ax); break;
                default: break;
                }
                store_temp_gpr(in->dst, "%rax");
                return in;
            }
            if (in->op == IR_EQ || in->op == IR_NE || in->op == IR_LT || in->op == IR_LE) {
                // `imm op src2` is equivalent to `src2 swapped_op imm`
                load_op_gpr(in->src2, "%rax", "%eax");
                emit_asm("cmp%c $%lld, %s", sz_sfx, (long long)imm, ax);
                if (can_fuse_cmp_branch(in)) {
                    IRInst *br = in->next;
                    bool on_true = (br->op == IR_JNZ);
                    const char *jcc = NULL;
                    switch (in->op) {
                    case IR_EQ: jcc = on_true ? "je"  : "jne"; break; // src2 == imm
                    case IR_NE: jcc = on_true ? "jne" : "je";  break; // src2 != imm
                    case IR_LT: jcc = on_true ? (is_uns ? "ja"  : "jg")  : (is_uns ? "jbe" : "jle"); break; // src2 > imm
                    case IR_LE: jcc = on_true ? (is_uns ? "jae" : "jge") : (is_uns ? "jb"  : "jl");  break; // src2 >= imm
                    default: break;
                    }
                    emit_asm("%s %s", jcc, br->src2.label);
                    return br;
                }
                if (in->op == IR_EQ)      emit_asm("sete %%al");
                else if (in->op == IR_NE) emit_asm("setne %%al");
                else if (in->op == IR_LT) emit_asm(is_uns ? "seta %%al" : "setg %%al");
                else if (in->op == IR_LE) emit_asm(is_uns ? "setae %%al" : "setge %%al");
                emit_asm("movzbl %%al, %%eax");
                store_temp_gpr(in->dst, "%rax");
                return in;
            }
        }

        
general_binop:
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
            if (can_fuse_cmp_branch(in)) {
                IRInst *br = in->next;
                bool on_true = (br->op == IR_JNZ);
                const char *jcc = NULL;
                switch (in->op) {
                case IR_EQ: jcc = on_true ? "je"  : "jne"; break;
                case IR_NE: jcc = on_true ? "jne" : "je";  break;
                case IR_LT: jcc = on_true ? (is_uns ? "jb"  : "jl")  : (is_uns ? "jae" : "jge"); break;
                case IR_LE: jcc = on_true ? (is_uns ? "jbe" : "jle") : (is_uns ? "ja"  : "jg");  break;
                default: break;
                }
                emit_asm("%s %s", jcc, br->src2.label);
                return br;
            }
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
        return in;
    }

    case IR_ARG:
        if (in->aux < *pending_arg_cap) {
            pending_args[in->aux] = in->src1;
            if (in->ret_ty && is_aggregate(in->ret_ty))
                pending_args[in->aux].ty = in->ret_ty;
        }
        return in;

    case IR_CALL: {
        Type *ret_ty = in->ret_ty ? in->ret_ty : in->dst.ty;
        bool has_sret = is_mem_struct(ret_ty);
        int gp = has_sret ? 1 : 0;
        int fp = 0;
        int stack_bytes = 0;

        bool on_stack[64] = {0};
        int reg_gp_start[64] = {0};
        int reg_fp_start[64] = {0};
        int stack_arg_off[64] = {0};

for (int i = 0; i < in->aux; i++) {
            Type *aty = pending_args[i].ty;
            if (is_aggregate(aty)) {
                int qwords = (aty->size + 7) / 8;
                int need_gp = 0, need_fp = 0;
                for (int q = 0; q < qwords; q++) {
                    if (eightbyte_is_sse(aty, q)) need_fp++;
                    else need_gp++;
                }
                if (aty->size <= 16 && gp + need_gp <= 6 && fp + need_fp <= 8) {
                    reg_gp_start[i] = gp;
                    reg_fp_start[i] = fp;
                    gp += need_gp;
                    fp += need_fp;
                } else {
                    on_stack[i] = true;
                    int a = (aty->align > 8) ? aty->align : 8;
                    stack_bytes = align_to(stack_bytes, a);
                    stack_arg_off[i] = stack_bytes;
                    stack_bytes += align_to(aty->size, 8);
                }
            } else if (is_flonum(aty)) {
                if (fp < 8) {
                    reg_fp_start[i] = fp++;
                } else {
                    on_stack[i] = true;
                    stack_arg_off[i] = stack_bytes;
                    stack_bytes += 8;
                }
            } else {
                if (gp < 6) {
                    reg_gp_start[i] = gp++;
                } else {
                    on_stack[i] = true;
                    stack_arg_off[i] = stack_bytes;
                    stack_bytes += 8;
                }
            }
        }

        int total_stack_args = align_to(stack_bytes, 16);

        // 1. Allocate 16-byte-aligned stack-argument area and copy stack arguments first
        if (total_stack_args > 0) {
            emit_asm("subq $%d, %%rsp", total_stack_args);
            for (int i = 0; i < in->aux; i++) {
                if (!on_stack[i])
                    continue;
                Type *aty = pending_args[i].ty;
                if (is_aggregate(aty)) {
                    load_op_gpr(pending_args[i], "%rsi", "%esi");
                    emit_asm("leaq %d(%%rsp), %%rdi", stack_arg_off[i]);
                    emit_asm("movl $%d, %%ecx", aty->size);
                    emit_asm("rep movsb");
                } else if (is_flonum(aty)) {
                    load_op_xmm(pending_args[i], 0);
                    emit_asm("movsd %%xmm0, %d(%%rsp)", stack_arg_off[i]);
                } else {
                    load_op_gpr(pending_args[i], "%rax", "%eax");
                    emit_asm("movq %%rax, %d(%%rsp)", stack_arg_off[i]);
                }
            }
        }

        // 2. Push register arguments temporarily before allocating stack-arg area
        for (int i = 0; i < in->aux; i++) {
            if (on_stack[i])
                continue;
            Type *aty = pending_args[i].ty;
            if (is_aggregate(aty)) {
                int qwords = (aty->size + 7) / 8;
                load_op_gpr(pending_args[i], "%rax", "%eax");
                for (int q = 0; q < qwords; q++)
                    emit_asm("pushq %d(%%rax)", q * 8);
            } else if (is_flonum(aty)) {
                load_op_xmm(pending_args[i], 0);
                emit_asm("subq $8, %%rsp");
                emit_asm("movsd %%xmm0, (%%rsp)");
            } else {
                load_op_gpr(pending_args[i], "%rax", "%eax");
                emit_asm("pushq %%rax");
            }
        }

        // Load indirect call target into %r10 BEFORE popping into %rsi/%r8/%r9
        bool is_direct = (in->src1.kind == OP_TEMP && direct_call_fn[in->src1.temp_id] != NULL);
        if (!is_direct) {
            load_op_gpr(in->src1, "%r10", "%r10d");
        }

        // 3. Pop register arguments in reverse order into their ABI registers
        for (int i = in->aux - 1; i >= 0; i--) {
            if (on_stack[i])
                continue;
            Type *aty = pending_args[i].ty;
            if (is_aggregate(aty)) {
                int qwords = (aty->size + 7) / 8;
                int g_idx = reg_gp_start[i];
                int f_idx = reg_fp_start[i];
                int g_slots[2], f_slots[2];
                for (int q = 0; q < qwords; q++) {
                    if (eightbyte_is_sse(aty, q)) f_slots[q] = f_idx++;
                    else g_slots[q] = g_idx++;
                }
                for (int q = qwords - 1; q >= 0; q--) {
                    if (eightbyte_is_sse(aty, q)) {
                        emit_asm("movsd (%%rsp), %%xmm%d", f_slots[q]);
                        emit_asm("addq $8, %%rsp");
                    } else {
                        emit_asm("popq %s", argreg64[g_slots[q]]);
                    }
                }
            } else if (is_flonum(aty)) {
                emit_asm("movsd (%%rsp), %%xmm%d", reg_fp_start[i]);
                emit_asm("addq $8, %%rsp");
            } else {
                emit_asm("popq %s", argreg64[reg_gp_start[i]]);
            }
        }

        // Pass hidden sret buffer address in %rdi
        if (has_sret) {
            emit_asm("leaq %d(%%rbp), %%rdi", temp_offset(in->dst.temp_id));
        }

        // 4. Emit call
        emit_asm("movb $%d, %%al", fp);
        if (is_direct) {
            Obj *fn = direct_call_fn[in->src1.temp_id];
            const char* sym = obj_symbol(fn);
            if (!fn->is_definition && !fn->is_static)
                emit_asm("call %s@PLT", sym);
            else
                emit_asm("call %s", sym);
        } else {
            emit_asm("call *%%r10");
        }

        if (total_stack_args > 0)
            emit_asm("addq $%d, %%rsp", total_stack_args);

        if (in->dst.kind != OP_NONE) {
            if (has_sret) {
                // Callee already copied the struct into temp_offset(dst)(%rbp)
            } else if (is_aggregate(ret_ty)) {
                int off = temp_offset(in->dst.temp_id);
                int g_ret = 0, f_ret = 0;
                int qwords = (ret_ty->size + 7) / 8;
                for (int q = 0; q < qwords; q++) {
                if (eightbyte_is_sse(ret_ty, q))
                    emit_asm("movsd %%xmm%d, %d(%%rbp)", f_ret++, off + q * 8);
                else
                    emit_asm("movq %s, %d(%%rbp)", (g_ret++ == 0) ? "%rax" : "%rdx", off + q * 8);
                }
            } else if (is_flonum(in->dst.ty)) {
                store_temp_xmm(in->dst, 0);
            } else {
                store_temp_gpr(in->dst, "%rax");
            }
        }
        return in;
    }

    case IR_RET:
        if (in->src1.kind != OP_NONE) {
            Type *rty = cur_fn->fn_obj->ty->return_ty;
            if (is_mem_struct(rty)) {
                emit_asm("movq %d(%%rbp), %%rdi", cur_fn->sret_offset);
                load_op_gpr(in->src1, "%rsi", "%esi");
                emit_asm("movl $%d, %%ecx", rty->size);
                emit_asm("rep movsb");
                emit_asm("movq %d(%%rbp), %%rax", cur_fn->sret_offset);
            } else if (is_aggregate(rty)) {
                load_op_gpr(in->src1, "%rsi", "%esi");
                emit_asm("movq 0(%%rsi), %%rax");
                if (rty->size > 8)
                    emit_asm("movq 8(%%rsi), %%rdx");
            } else if (is_flonum(in->src1.ty)) {
                load_op_xmm(in->src1, 0);
            } else {
                load_op_gpr(in->src1, "%rax", "%eax");
            }
        }
        if (in->next != NULL)
            emit_asm("jmp .L.return.%s", cur_fn->fn_obj->name);
        return in;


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
        return in;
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
            return in;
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
        return in;
    }
    case IR_BSWAP16: {
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("rolw $8, %%ax");
        emit_asm("movzwl %%ax, %%eax");
        store_temp_gpr(in->dst, "%rax");
        return in;
    }
    case IR_BSWAP32: {
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("bswapl %%eax");
        store_temp_gpr(in->dst, "%rax");
        return in;
    }
    case IR_BSWAP64: {
        load_op_gpr(in->src1, "%rax", "%eax");
        emit_asm("bswapq %%rax");
        store_temp_gpr(in->dst, "%rax");
        return in;
    }
    }

    return in;
}


static void store_incoming_params(IRFunc *ir_fn) {
    Obj* fn = ir_fn->fn_obj;

    // Pass 1: save va_area, hidden sret pointer, and all register passed params
    // before any stack-arg copy can clobber %rdi/%rsi/%rcx/%rax/%xmm0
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

    int gp = 0, fp = 0;
    if (is_mem_struct(fn->ty->return_ty)) {
        emit_asm("movq %%rdi, %d(%%rbp)", ir_fn->sret_offset);
        gp = 1;
    }

    for (Obj *p = fn->params; p; p = p->next) {
        if (is_aggregate(p->ty)) {
            int qwords = (p->ty->size + 7) / 8;
            int need_gp = 0, need_fp = 0;
            for (int q = 0; q < qwords; q++) {
                if (eightbyte_is_sse(p->ty, q)) need_fp++;
                else need_gp++;
            }
            if (p->ty->size <= 16 && gp + need_gp <= 6 && fp + need_fp <= 8) {
                for (int i = 0; i < qwords; i++) {
                    if (eightbyte_is_sse(p->ty, i))
                        emit_asm("movsd %%xmm%d, %d(%%rbp)", fp++, p->offset + i * 8);
                    else
                        emit_asm("movq %s, %d(%%rbp)", argreg64[gp++], p->offset + i * 8);
                }
            }
        } else if (is_flonum(p->ty)) {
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

    // Pass 2: copy stack passed parameters (safe to clobber %rdi, %rsi, %rcx, %rax, %xmm0 now)
    gp = is_mem_struct(fn->ty->return_ty) ? 1 : 0;
    fp = 0;
    int stack_off = 16;

    for (Obj *p = fn->params; p; p = p->next) {
        if (is_aggregate(p->ty)) {
            int qwords = (p->ty->size + 7) / 8;
            if (p->ty->size <= 16 && gp + qwords <= 6) {
                gp += qwords;
            } else {
                int a = (p->ty->align > 8) ? p->ty->align : 8;
                stack_off = align_to(stack_off, a);
                emit_asm("leaq %d(%%rbp), %%rdi", p->offset);
                emit_asm("leaq %d(%%rbp), %%rsi", stack_off);
                emit_asm("movl $%d, %%ecx", p->ty->size);
                emit_asm("rep movsb");
                stack_off += align_to(p->ty->size, 8);
            }
        } else if (is_flonum(p->ty)) {
            if (fp < 8) {
                fp++;
            } else {
                if (p->ty->kind == TY_FLOAT) {
                    emit_asm("movss %d(%%rbp), %%xmm0", stack_off);
                    emit_asm("movss %%xmm0, %d(%%rbp)", p->offset);
                } else {
                    emit_asm("movsd %d(%%rbp), %%xmm0", stack_off);
                    emit_asm("movsd %%xmm0, %d(%%rbp)", p->offset);
                }
                stack_off += 8;
            }
        } else {
            if (gp < 6) {
                gp++;
            } else {
                emit_asm("movq %d(%%rbp), %%rax", stack_off);
                if (p->ty->size == 1)
                    emit_asm("movb %%al, %d(%%rbp)", p->offset);
                else if (p->ty->size == 2)
                    emit_asm("movw %%ax, %d(%%rbp)", p->offset);
                else if (p->ty->size == 4)
                    emit_asm("movl %%eax, %d(%%rbp)", p->offset);
                else
                    emit_asm("movq %%rax, %d(%%rbp)", p->offset);
                stack_off += 8;
            }
        }
    }
}


static int cmp_interval_start(const void *a, const void *b) {
    return ((const LiveInterval *)a)->start - ((const LiveInterval *)b)->start;
}

static void allocate_registers(IRFunc *fn, bool enable_regalloc) {
    int cap = fn->temp_count > 0 ? fn->temp_count : 1;
    temp_reg = malloc(cap * sizeof(int));
    for (int i = 0; i < cap; i++)
        temp_reg[i] = -1;
    memset(callee_reg_used, 0, sizeof(callee_reg_used));

    // When -fno-regalloc (or -O0/-O1) is active, leave all temps spilled to stack slots
    if (!enable_regalloc)
        return;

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

        bool fused_cmp = can_fuse_cmp_branch(in);
        bool folded_addr = is_folded_addr_inst(in);

        Operand ops[3] = { in->dst, in->src1, in->src2 };
        for (int k = 0; k < 3; k++) {
            if (k == 0 && (fused_cmp || folded_addr)) continue;
            if (ops[k].kind != OP_TEMP) continue;
            int id = ops[k].temp_id;
            if (direct_local_var[id] != NULL || direct_call_fn[id] != NULL) continue;
            if (intervals[id].start == -1)
                intervals[id].start = i;
            if (i > intervals[id].end)
                intervals[id].end = i;
            if (is_flonum(ops[k].ty) || is_aggregate(ops[k].ty))
                intervals[id].is_float = true;
        }

        // If this IR_LOAD or IR_STORE folds an address expression, extend the
        // underlying base and index temporaries' live intervals to instruction `i`.
        if (in->op == IR_LOAD || in->op == IR_STORE) {
            AddrMode am;
            if (match_addr_mode(in->src1, in, &am)) {
                if (am.base && am.base->kind == OP_TEMP) {
                    int b_id = am.base->temp_id;
                    if (!direct_local_var[b_id] && !direct_call_fn[b_id]) {
                        if (intervals[b_id].start == -1) intervals[b_id].start = i;
                        if (i > intervals[b_id].end)     intervals[b_id].end = i;
                    }
                }
                if (am.has_index && am.index && am.index->kind == OP_TEMP) {
                    int x_id = am.index->temp_id;
                    if (!direct_local_var[x_id] && !direct_call_fn[x_id]) {
                        if (intervals[x_id].start == -1) intervals[x_id].start = i;
                        if (i > intervals[x_id].end)     intervals[x_id].end = i;
                    }
                }
            }
        }
    }

    // 3. Extend live intervals across backward jump loops
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < inst_count; i++) {
            IRInst *in = insts[i];
            if (in->op == IR_JMP || in->op == IR_JZ || in->op == IR_JNZ) {
                const char* target = (in->op == IR_JMP) ? in->src1.label : in->src2.label;
                for (int j = 0; j < i; j++) {
                    if (insts[j]->op == IR_LABEL && strcmp(insts[j]->src1.label, target) == 0) {
                        for (int t = 0; t < cap; t++) {
                            if (intervals[t].start != -1 &&
                                intervals[t].start < j &&
                                intervals[t].end >= j &&
                                intervals[t].end < i) {
                                intervals[t].end = i;
                                changed = true;
                            }
                        }
                        break;
                    }
                }
            }
        }
    }

    // 4. Mark intervals that strictly cross a call or clobbering pseudo-op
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

        for (int r = 0; r < NUM_ALLOC_REGS; r++) {
            if (reg_end[r] != -1 && reg_end[r] < iv.start)
                reg_end[r] = -1;
        }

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
    }

// 7. Re-compact stack slots with multi-qword sizing for aggregate temporaries
    active_temp_count = 0;
    for (int t = 0; t < cap; t++) {
        if (intervals[t].start != -1 && temp_reg[t] == -1) {
            int qw = temp_qwords(t);
            active_temp_count += qw;
            temp_slot_map[t] = active_temp_count - 1;
        } else {
            temp_slot_map[t] = -1;
        }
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
            fprintf(out, "%s:\n", sym);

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

void codegen_x86(Obj *globals, IRFunc *ir_list, FILE *output, const OptConfig *opt) {
    out = output;
    bool enable_direct_mem = opt ? opt->direct_memory : false;
    bool enable_regalloc   = opt ? opt->reg_alloc : false;

    // 1. Emit global variables (.data / .bss)
    emit_data(globals);

    // 2. Emit functions (.text)
    fprintf(out, "  .text\n");
    Operand pending_args[64];
    int pending_cap = 64;

    for (IRFunc *fn = ir_list; fn; fn = fn->next) {
        cur_fn = fn;
        Obj *obj = fn->fn_obj;

        build_temp_slot_map(fn, enable_direct_mem);
        allocate_registers(fn, enable_regalloc);

        const char* fn_sym = obj_symbol(obj);

        if (!obj->is_static)
            fprintf(out, "  .globl %s\n", fn_sym);
        fprintf(out, "%s:\n", fn_sym);

        int max_align = 16;
        for (Obj *var = obj->locals; var; var = var->next) {
            if (var->align > max_align)
                max_align = var->align;
        }

        int saved_count = 0;
        for (int r = FIRST_CALLEE_SAVED; r < NUM_ALLOC_REGS; r++) {
            if (callee_reg_used[r])
                saved_count++;
        }
        saved_reg_bytes = saved_count * 8;

        // Shift C local variables below the pushed callee-saved registers so they never overlap
        if (saved_reg_bytes > 0) {
            for (Obj *var = obj->locals; var; var = var->next)
                var->offset -= saved_reg_bytes;
        }

        if (is_mem_struct(obj->ty->return_ty)) {
            obj->stack_size += 8;
            fn->sret_offset = -(saved_reg_bytes + obj->stack_size);
        }

        int raw_frame = obj->stack_size + active_temp_count * 8;
        int total_frame = align_to(raw_frame + saved_reg_bytes, max_align) - saved_reg_bytes;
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

        store_incoming_params(fn);

        for (IRInst *in = fn->head; in; in = in->next)
            in = gen_ir_inst(in, pending_args, &pending_cap);

        // Epilogue
        fprintf(out, ".L.return.%s:\n", obj->name);
        if (max_align > 16) {
            emit_asm("leaq -%d(%%rbp), %%rsp", saved_reg_bytes);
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
        free(temp_ty);
        temp_ty = NULL;
        free(direct_local_var);
        direct_local_var = NULL;
        free(temp_reg);
        temp_reg = NULL;
        free(direct_call_fn);
        direct_call_fn = NULL;
        free(is_struct_buf);
        is_struct_buf = NULL;
        free(temp_use_count);
        temp_use_count = NULL;
        free(temp_def_inst);
        temp_def_inst = NULL;
    }
}