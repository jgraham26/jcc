#include <stdbool.h>
#include <stdlib.h>
#include <stdio.h>
#include <assert.h>
#include <string.h>

#include "parser.h"
#include "ir.h"
#include "opt.h"

static IRFunc *cur_ir_fn;
static Type *ptr_type;

static Operand op_none(void) {
    return (Operand){ .kind = OP_NONE };
}

static Operand new_temp(Type *ty) {
    return (Operand){
        .kind = OP_TEMP,
        .ty = ty ? ty : ty_int,
        .temp_id = cur_ir_fn->temp_count++,
    };
}

static Operand op_imm(int64_t val, Type *ty) {
    return (Operand){
        .kind = OP_IMM,
        .ty = ty ? ty : ty_int,
        .ival = val,
    };
}

static Operand op_fimm(long double val, Type *ty) {
    return (Operand){
        .kind = OP_FIMM,
        .ty = ty ? ty : ty_double,
        .fval = val,
    };
}

static Operand op_var(Obj *var) {
    return (Operand){
        .kind = OP_VAR,
        .ty = var->ty,
        .var = var,
    };
}

static Operand op_label(const char *name) {
    return (Operand){
        .kind = OP_LABEL,
        .label = name,
    };
}

static char *new_ir_label(const char *prefix) {
    static int global_label_id = 0;
    char *buf = malloc(32);
    snprintf(buf, 32, ".L.%s.%d", prefix, global_label_id++);
    return buf;
}

static IRInst *emit(IROp op, Operand dst, Operand src1, Operand src2) {
    IRInst *inst = calloc(1, sizeof(IRInst));
    inst->op = op;
    inst->dst = dst;
    inst->src1 = src1;
    inst->src2 = src2;

    if (!cur_ir_fn->head) {
        cur_ir_fn->head = cur_ir_fn->tail = inst;
    } else {
        inst->prev = cur_ir_fn->tail;
        cur_ir_fn->tail->next = inst;
        cur_ir_fn->tail = inst;
    }
    return inst;
}

static void emit_label(const char *label) {
    emit(IR_LABEL, op_none(), op_label(label), op_none());
}

static void emit_jmp(const char *label) {
    emit(IR_JMP, op_none(), op_label(label), op_none());
}

static void emit_jz(Operand cond, const char *label) {
    emit(IR_JZ, op_none(), cond, op_label(label));
}

static void emit_jnz(Operand cond, const char *label) {
    emit(IR_JNZ, op_none(), cond, op_label(label));
}

static Operand gen_expr(Node *node);
static void gen_stmt(Node *node);
static void gen_cond(Node *node, const char *true_lbl, const char *false_lbl);

static Operand gen_addr(Node *node) {
    switch (node->kind) {
    case ND_VAR: {
        Operand dst = new_temp(ptr_type);
        if (node->var->is_local)
            emit(IR_ADDR_LOCAL, dst, op_var(node->var), op_none());
        else
            emit(IR_ADDR_GLOBAL, dst, op_var(node->var), op_none());
        return dst;
    }
    case ND_DEREF:
        // Address of (*p) is simply the pointer value p
        return gen_expr(node->lhs);

    case ND_COMMA:
        gen_expr(node->lhs);
        return gen_addr(node->rhs);

    case ND_MEMBER: {
        // Compute base struct address, then add byte offset of member
        Operand base_addr = gen_addr(node->lhs);
        if (node->member->offset == 0)
            return base_addr;

        Operand off = new_temp(ty_long);
        emit(IR_IMM, off, op_imm(node->member->offset, ty_long), op_none());

        Operand dst = new_temp(ptr_type);
        emit(IR_ADD, dst, base_addr, off);
        return dst;
    }
    default:
        fprintf(stderr, "IR error: expression is not an lvalue (kind=%d)\n", node->kind);
        exit(1);
    }
}

static Operand emit_load(Operand addr, Type *ty) {
    // Aggregates are represented by their address. Keep the aggregate type on
    // the operand for structs/unions so by-value call args are classified as
    // aggregates (copied) instead of plain pointers.

    if (ty->kind == TY_STRUCT || ty->kind == TY_UNION) {
        addr.ty = ty;
        return addr;
    }

    if (ty->kind == TY_ARRAY || ty->kind == TY_FUNC) {
        return addr;
    }

    Operand dst = new_temp(ty);
    emit(IR_LOAD, dst, addr, op_none());
    return dst;
}

static void emit_store(Operand addr, Operand val, Type *ty) {
    if (ty->kind == TY_STRUCT || ty->kind == TY_UNION) {
        IRInst *inst = emit(IR_MEMCPY, addr, val, op_none());
        inst->aux = ty->size;
        return;
    }
    emit(IR_STORE, op_none(), addr, val);
}

static IROp binary_op_to_ir(NodeKind kind) {
    switch (kind) {
    case ND_ADD:    return IR_ADD;
    case ND_SUB:    return IR_SUB;
    case ND_MUL:    return IR_MUL;
    case ND_DIV:    return IR_DIV;
    case ND_MOD:    return IR_MOD;
    case ND_BITAND: return IR_BITAND;
    case ND_BITOR:  return IR_BITOR;
    case ND_BITXOR: return IR_BITXOR;
    case ND_SHL:    return IR_SHL;
    case ND_SHR:    return IR_SHR;
    case ND_EQ:     return IR_EQ;
    case ND_NE:     return IR_NE;
    case ND_LT:     return IR_LT;
    case ND_LE:     return IR_LE;
    default:
        assert(false && "unexpected binary NodeKind");
        return IR_ADD;
    }
}

static Type *bitfield_storage_type(Member *mem) {
    int needed_bytes = (mem->bit_offset + mem->bit_width + 7) / 8;
    if (needed_bytes <= 1) return mem->ty->is_unsigned ? ty_uchar  : ty_char;
    if (needed_bytes <= 2) return mem->ty->is_unsigned ? ty_ushort : ty_short;
    if (needed_bytes <= 4) return mem->ty->is_unsigned ? ty_uint   : ty_int;
    return mem->ty;
}

static Operand emit_bitfield_read(Node *node) {
    Member *mem = node->member;
    Operand addr = gen_addr(node);
    Type* stor_ty = bitfield_storage_type(mem);
    Operand raw = emit_load(addr, stor_ty);

    // node->ty is already integer-promoted (int/uint for <=32-bit, long/ulong for 64-bit)
    Type *work_ty = (mem->ty->size < 4) ? node->ty : mem->ty;
    if (mem->ty->size < 4) {
        Operand prom = new_temp(work_ty);
        emit(IR_CAST, prom, raw, op_none());
        raw = prom;
    }

    int total_bits = work_ty->size * 8;
    int shl_amt = total_bits - (mem->bit_offset + mem->bit_width);
    int shr_amt = total_bits - mem->bit_width;

    Operand cur = raw;
    if (shl_amt > 0) {
        Operand s1 = new_temp(work_ty);
        emit(IR_SHL, s1, cur, op_imm(shl_amt, work_ty));
        cur = s1;
    }
    if (shr_amt > 0) {
        Operand s2 = new_temp(work_ty);
        emit(IR_SHR, s2, cur, op_imm(shr_amt, work_ty));
        cur = s2;
    }

    if (mem->ty->kind == TY_BOOL) {
        Operand b = new_temp(mem->ty);
        emit(IR_CAST, b, cur, op_none());
        return b;
    }

    return cur;
}

static Operand emit_bitfield_write(Node *node) {
    Member *mem = node->lhs->member;
    Operand addr = gen_addr(node->lhs);
    Operand rhs = gen_expr(node->rhs);
    Type* stor_ty = bitfield_storage_type(mem);

    Type *work_ty = (mem->ty->size < 4)
        ? (mem->ty->is_unsigned ? ty_uint : ty_int)
        : mem->ty;

    Operand val = new_temp(work_ty);
    emit(IR_CAST, val, rhs, op_none());

    uint64_t width_mask = (mem->bit_width == 64)
        ? ~0ULL
        : ((1ULL << mem->bit_width) - 1);
    uint64_t clear_mask = ~(width_mask << mem->bit_offset);

    // Mask input value to bit_width and shift into position
    Operand masked_val = new_temp(work_ty);
    emit(IR_BITAND, masked_val, val, op_imm((int64_t)width_mask, work_ty));

    Operand positioned = masked_val;
    if (mem->bit_offset > 0) {
        positioned = new_temp(work_ty);
        emit(IR_SHL, positioned, masked_val, op_imm(mem->bit_offset, work_ty));
    }

    // Read-modify-write the underlying storage unit
    Operand existing = emit_load(addr, stor_ty);
    if (stor_ty->size < 4) {
        Operand ext_prom = new_temp(work_ty);
        emit(IR_CAST, ext_prom, existing, op_none());
        existing = ext_prom;
    }

    Operand cleared = new_temp(work_ty);
    emit(IR_BITAND, cleared, existing, op_imm((int64_t)clear_mask, work_ty));

    Operand merged = new_temp(work_ty);
    emit(IR_BITOR, merged, cleared, positioned);

    Operand to_store = merged;
    if (stor_ty->size < 4) {
        to_store = new_temp(stor_ty);
        emit(IR_CAST, to_store, merged, op_none());
    }
    emit_store(addr, to_store, stor_ty);

    // Return the stored bitfield value (sign-extended if signed)
    int total_bits = work_ty->size * 8;
    int shift = total_bits - mem->bit_width;
    if (!mem->ty->is_unsigned && mem->ty->kind != TY_BOOL && shift > 0) {
        Operand s1 = new_temp(work_ty);
        Operand s2 = new_temp(work_ty);
        emit(IR_SHL, s1, masked_val, op_imm(shift, work_ty));
        emit(IR_SHR, s2, s1, op_imm(shift, work_ty));
        return s2;
    }
    return masked_val;
}

// Evaluate `node` in a boolean control-flow context:
// - If `true_lbl` is non-NULL, jump to `true_lbl` when truthy (and fall through when falsy).
// - If `false_lbl` is non-NULL, jump to `false_lbl` when falsy (and fall through when truthy).
// Exactly one of `true_lbl` or `false_lbl` is non-NULL at every call site.
static void gen_cond(Node *node, const char *true_lbl, const char *false_lbl) {
    switch (node->kind) {
    case ND_LOGAND: {
        if (false_lbl) {
            // Fall through on true: if either side is false, jump straight to false_lbl
            gen_cond(node->lhs, NULL, false_lbl);
            gen_cond(node->rhs, NULL, false_lbl);
        } else {
            // Jump to true_lbl on true: if lhs is false, skip rhs and fall through
            char *skip_lbl = new_ir_label("and_skip");
            gen_cond(node->lhs, NULL, skip_lbl);
            gen_cond(node->rhs, true_lbl, NULL);
            emit_label(skip_lbl);
        }
        return;
    }

    case ND_LOGOR: {
        if (true_lbl) {
            // Fall through on false: if either side is true, jump straight to true_lbl
            gen_cond(node->lhs, true_lbl, NULL);
            gen_cond(node->rhs, true_lbl, NULL);
        } else {
            // Jump to false_lbl on false: if lhs is true, skip rhs and fall through
            char *skip_lbl = new_ir_label("or_skip");
            gen_cond(node->lhs, skip_lbl, NULL);
            gen_cond(node->rhs, NULL, false_lbl);
            emit_label(skip_lbl);
        }
        return;
    }

    case ND_NOT:
        // Swap target sense without emitting IR_NOT
        gen_cond(node->lhs, false_lbl, true_lbl);
        return;

    case ND_COMMA:
        gen_expr(node->lhs);
        gen_cond(node->rhs, true_lbl, false_lbl);
        return;

    case ND_CAST:
        if (node->ty && node->lhs->ty &&
            node->ty->kind != TY_FLOAT && node->ty->kind != TY_DOUBLE && node->ty->kind != TY_LDOUBLE &&
            node->lhs->ty->kind != TY_FLOAT && node->lhs->ty->kind != TY_DOUBLE && node->lhs->ty->kind != TY_LDOUBLE &&
            (node->ty->kind == TY_BOOL || node->ty->size >= node->lhs->ty->size)) {
            gen_cond(node->lhs, true_lbl, false_lbl);
            return;
        }
        break;

    default:
        break;
    }

    // Fallback: evaluate expression and branch on zero / non-zero
    Operand val = gen_expr(node);
    if (false_lbl)
        emit_jz(val, false_lbl);
    else
        emit_jnz(val, true_lbl);
}

static Operand gen_expr(Node *node) {
    switch (node->kind) {
    case ND_NULL_EXPR:
        return op_none();

    case ND_NUM: {
        Operand dst = new_temp(node->ty);
        if (node->ty->kind == TY_FLOAT || node->ty->kind == TY_DOUBLE ||
            node->ty->kind == TY_LDOUBLE) {
            emit(IR_FIMM, dst, op_fimm(node->fval, node->ty), op_none());
        } else {
            emit(IR_IMM, dst, op_imm(node->val, node->ty), op_none());
        }
        return dst;
    }

    case ND_MEMBER:
        if (node->member->is_bitfield)
            return emit_bitfield_read(node);
        // Fall through to standard address + load for regular struct/union members
    // FALLTHRU
    case ND_VAR:
    case ND_DEREF: {
        Operand addr = gen_addr(node);
        return emit_load(addr, node->ty);
    }

    case ND_ADDR:
        return gen_addr(node->lhs);

    case ND_ASSIGN: {
        if (node->lhs->kind == ND_MEMBER && node->lhs->member->is_bitfield) return emit_bitfield_write(node);
        Operand addr = gen_addr(node->lhs);
        Operand val = gen_expr(node->rhs);
        emit_store(addr, val, node->ty);
        return val;
    }

    case ND_MEMZERO:
        emit(IR_MEMZERO, op_none(), op_var(node->var), op_none());
        return op_none();

    case ND_COMMA:
        gen_expr(node->lhs);
        return gen_expr(node->rhs);

    case ND_CAST: {
        Operand src = gen_expr(node->lhs);
        if (node->ty->kind == TY_VOID)
            return op_none();
        Operand dst = new_temp(node->ty);
        emit(IR_CAST, dst, src, op_none());
        return dst;
    }

    case ND_NEG:
    case ND_BITNOT:
    case ND_NOT: {
        Operand src = gen_expr(node->lhs);
        Operand dst = new_temp(node->ty);
        IROp op = (node->kind == ND_NEG) ? IR_NEG :
                  (node->kind == ND_BITNOT) ? IR_BITNOT : IR_NOT;
        emit(op, dst, src, op_none());
        return dst;
    }

    // Short-circuit logical AND: lhs && rhs
    case ND_LOGAND: {
        char *false_lbl = new_ir_label("and_false");
        char *end_lbl   = new_ir_label("and_end");
        Operand res     = new_temp(ty_int);

        gen_cond(node, NULL, false_lbl);

        emit(IR_IMM, res, op_imm(1, ty_int), op_none());
        emit_jmp(end_lbl);

        emit_label(false_lbl);
        emit(IR_IMM, res, op_imm(0, ty_int), op_none());

        emit_label(end_lbl);
        return res;
    }

    // Short-circuit logical OR: lhs || rhs
    case ND_LOGOR: {
        char *true_lbl = new_ir_label("or_true");
        char *end_lbl  = new_ir_label("or_end");
        Operand res    = new_temp(ty_int);

        gen_cond(node, true_lbl, NULL);

        emit(IR_IMM, res, op_imm(0, ty_int), op_none());
        emit_jmp(end_lbl);

        emit_label(true_lbl);
        emit(IR_IMM, res, op_imm(1, ty_int), op_none());

        emit_label(end_lbl);
        return res;
    }

    // Ternary conditional: cond ? then : els
    case ND_COND: {
        char *else_lbl = new_ir_label("cond_else");
        char *end_lbl  = new_ir_label("cond_end");
        Operand res    = (node->ty->kind == TY_VOID) ? op_none() : new_temp(node->ty);

        gen_cond(node->cond, NULL, else_lbl);

        Operand then_val = gen_expr(node->then);
        if (res.kind != OP_NONE)
            emit(IR_MOV, res, then_val, op_none());
        emit_jmp(end_lbl);

        emit_label(else_lbl);
        Operand else_val = gen_expr(node->els);
        if (res.kind != OP_NONE)
            emit(IR_MOV, res, else_val, op_none());

        emit_label(end_lbl);
        return res;
    }
    // Function call: fn(arg0, arg1, ...)
    case ND_FUNCALL: {
        // Evaluate all arguments first into temporaries so nested calls don't clobber args
        int nargs = 0;
        for (Node *a = node->args; a; a = a->next)
            nargs++;

        Operand *arg_temps = calloc(nargs > 0 ? nargs : 1, sizeof(Operand));
        Type **arg_tys = calloc(nargs > 0 ? nargs : 1, sizeof(Type));
        int idx = 0;
        for (Node *a = node->args; a; a = a->next) {
            arg_tys[idx] = a->ty;
            arg_temps[idx++] = gen_expr(a);
        }

        Operand fn_addr = gen_expr(node->lhs);

        for (int i = 0; i < nargs; i++) {
            IRInst *arg_inst = emit(IR_ARG, op_none(), arg_temps[i], op_none());
            arg_inst->aux = i;
            if (arg_tys[i] && (arg_tys[i]->kind == TY_STRUCT || arg_tys[i]->kind == TY_UNION))
                arg_inst->ret_ty = arg_tys[i];
        }
        free(arg_tys);
        free(arg_temps);

        Operand dst = (node->ty->kind == TY_VOID) ? op_none() : new_temp(node->ty);
        IRInst *call_inst = emit(IR_CALL, dst, fn_addr, op_none());
        call_inst->aux = nargs;
        call_inst->ret_ty = node->ty;
        return dst;
    }

    // GNU Statement Expression: ({ stmt1; stmt2; expr; })
    case ND_STMT_EXPR: {
        for (Node *n = node->body; n; n = n->next) {
            if (!n->next && n->kind == ND_EXPR_STMT)
                return gen_expr(n->lhs);
            gen_stmt(n);
        }
        return op_none();
    }

    // Standard binary operators
    case ND_ADD: case ND_SUB: case ND_MUL: case ND_DIV: case ND_MOD:
    case ND_BITAND: case ND_BITOR: case ND_BITXOR:
    case ND_SHL: case ND_SHR:
    case ND_EQ: case ND_NE: case ND_LT: case ND_LE: {
        Operand lhs = gen_expr(node->lhs);
        Operand rhs = gen_expr(node->rhs);
        Operand dst = new_temp(node->ty);
        emit(binary_op_to_ir(node->kind), dst, lhs, rhs);
        return dst;
    }

    case ND_VA_START: {
        Operand ap = gen_expr(node->lhs);
        Operand save_area = new_temp(NULL);
        emit(IR_ADDR_LOCAL, save_area, op_var(cur_ir_fn->fn_obj->va_area), op_none());
        emit(IR_VA_START, op_none(), ap, save_area);
        return op_none();
    }

    case ND_VA_COPY: {
        Operand dest = gen_expr(node->lhs);
        Operand src = gen_expr(node->rhs);
        IRInst *in = emit(IR_MEMCPY, dest, src, op_none());
        in->aux = 24; // sizeof(struct __va_elem)
        return op_none();
    }

    case ND_VA_ARG: {
        Operand ap = gen_expr(node->lhs);
        Operand dst = new_temp(node->ty);
        emit(IR_VA_ARG, dst, ap, op_none());
        return dst;
    }

    case ND_BSWAP16:
    case ND_BSWAP32:
    case ND_BSWAP64: {
        Operand src = gen_expr(node->lhs);
        Operand dst = new_temp(node->ty);
        IROp op = (node->kind == ND_BSWAP16) ? IR_BSWAP16 :
                  (node->kind == ND_BSWAP32) ? IR_BSWAP32 : IR_BSWAP64;
        emit(op, dst, src, op_none());
        return dst;
    }

    default:
        fprintf(stderr, "IR error: unhandled expression node kind %d\n", node->kind);
        exit(1);
    }
}

static void gen_stmt(Node *node) {
    if (!node)
        return;

    switch (node->kind) {
    case ND_BLOCK:
        for (Node *n = node->body; n; n = n->next)
            gen_stmt(n);
        return;

    case ND_EXPR_STMT:
        gen_expr(node->lhs);
        return;

    case ND_RETURN: {
        Operand val = node->lhs ? gen_expr(node->lhs) : op_none();
        emit(IR_RET, op_none(), val, op_none());
        return;
    }

    case ND_IF: {
        char *else_lbl = new_ir_label("if_else");
        char *end_lbl  = new_ir_label("if_end");

        gen_cond(node->cond, NULL, node->els ? else_lbl : end_lbl);

        gen_stmt(node->then);
        if (node->els) {
            emit_jmp(end_lbl);
            emit_label(else_lbl);
            gen_stmt(node->els);
        }
        emit_label(end_lbl);
        return;
    }

    case ND_FOR: {
        char *begin_lbl = new_ir_label("for_begin");

        if (node->init)
            gen_stmt(node->init);

        emit_label(begin_lbl);
        if (node->cond) {
            gen_cond(node->cond, NULL, node->brk_label);
        }

        gen_stmt(node->then);

        emit_label(node->cont_label);
        if (node->inc)
            gen_expr(node->inc);

        emit_jmp(begin_lbl);
        emit_label(node->brk_label);
        return;
    }

    case ND_DO: {
        char *begin_lbl = new_ir_label("do_begin");

        emit_label(begin_lbl);
        gen_stmt(node->then);

        emit_label(node->cont_label);
        gen_cond(node->cond, begin_lbl, NULL);

        emit_label(node->brk_label);
        return;
    }

    case ND_SWITCH: {
        Operand cond = gen_expr(node->cond);

        // Emit linear comparison dispatch table for each case label
        for (Node *c = node->case_next; c; c = c->case_next) {
            Operand case_val = new_temp(node->cond->ty);
            emit(IR_IMM, case_val, op_imm(c->val, node->cond->ty), op_none());

            Operand cmp = new_temp(ty_int);
            emit(IR_EQ, cmp, cond, case_val);
            emit_jnz(cmp, c->label);
        }

        if (node->default_case)
            emit_jmp(node->default_case->label);
        else
            emit_jmp(node->brk_label);

        gen_stmt(node->then);
        emit_label(node->brk_label);
        return;
    }

    case ND_CASE:
        emit_label(node->label);
        gen_stmt(node->lhs);
        return;

    case ND_GOTO:
        emit_jmp(node->unique_label);
        return;

    case ND_LABEL:
        emit_label(node->unique_label);
        gen_stmt(node->lhs);
        return;

    default:
        fprintf(stderr, "IR error: unhandled statement node kind %d\n", node->kind);
        exit(1);
    }
}

IRFunc *ast_to_tac(Obj *globals) {
    if (!ptr_type) {
        ptr_type = calloc(1, sizeof(Type));
        ptr_type->kind = TY_PTR;
        ptr_type->size = 8;
        ptr_type->align = 8;
        ptr_type->is_unsigned = true;
    }

    IRFunc head = {0};
    IRFunc *cur = &head;

    for (Obj *fn = globals; fn; fn = fn->next) {
        if (!fn->is_function || !fn->is_definition)
            continue;

        cur_ir_fn = calloc(1, sizeof(IRFunc));
        cur_ir_fn->fn_obj = fn;

        // Assign stack offsets to local variables (8-byte aligned slots)
        int offset = 0;
        for (Obj *var = fn->locals; var; var = var->next) {
            int align = var->align > 0 ? var->align : 8;
            offset = (offset + align - 1) / align * align;
            offset += var->ty->size;
            var->offset = -offset;
        }
        fn->stack_size = (offset + 15) / 16 * 16;

        gen_stmt(fn->body);

        // Ensure implicit fallthrough return at end of function
        emit(IR_RET, op_none(), op_none(), op_none());

        cur = cur->next = cur_ir_fn;
    }

    return head.next;
}

static void print_operand(Operand op) {
    switch (op.kind) {
    case OP_TEMP:  printf("t%d", op.temp_id); break;
    case OP_IMM:   printf("%lld", (long long)op.ival); break;
    case OP_FIMM:  printf("%Lg", op.fval); break;
    case OP_VAR:   printf("%s", op.var->name); break;
    case OP_LABEL: printf("%s", op.label); break;
    default:       break;
    }
}

void dump_tac(IRFunc *ir_list) {
    for (IRFunc *fn = ir_list; fn; fn = fn->next) {
        printf("func %s (stack=%dB, temps=%d):\n",
               fn->fn_obj->name, fn->fn_obj->stack_size, fn->temp_count);

        for (IRInst *in = fn->head; in; in = in->next) {
            if (in->op == IR_LABEL) {
                printf("%s:\n", in->src1.label);
                continue;
            }

            printf("  ");
            switch (in->op) {
            case IR_IMM:
            case IR_FIMM:
            case IR_MOV:
                print_operand(in->dst); printf(" = "); print_operand(in->src1); break;
            case IR_CAST:
                print_operand(in->dst); printf(" = cast(size=%d) ", in->dst.ty->size);
                print_operand(in->src1); break;
            case IR_ADDR_LOCAL:
                print_operand(in->dst); printf(" = &local(%s, %d)",
                in->src1.var->name, in->src1.var->offset); break;
            case IR_ADDR_GLOBAL:
                print_operand(in->dst); printf(" = &global(%s)", in->src1.var->name); break;
            case IR_LOAD:
                print_operand(in->dst); printf(" = load%d [", in->dst.ty->size);
                print_operand(in->src1); printf("]"); break;
            case IR_STORE:
                printf("store%d [", in->src2.ty->size); print_operand(in->src1);
                printf("] = "); print_operand(in->src2); break;
            case IR_MEMZERO:
                printf("memzero %s (%dB)", in->src1.var->name, in->src1.var->ty->size); break;
            case IR_MEMCPY:
                printf("memcpy ["); print_operand(in->dst); printf("], [");
                print_operand(in->src1); printf("], %d", in->aux); break;
            case IR_ADD:    print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" + ");  print_operand(in->src2); break;
            case IR_SUB:    print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" - ");  print_operand(in->src2); break;
            case IR_MUL:    print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" * ");  print_operand(in->src2); break;
            case IR_DIV:    print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" / ");  print_operand(in->src2); break;
            case IR_MOD:    print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" %% "); print_operand(in->src2); break;
            case IR_BITAND: print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" & ");  print_operand(in->src2); break;
            case IR_BITOR:  print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" | ");  print_operand(in->src2); break;
            case IR_BITXOR: print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" ^ ");  print_operand(in->src2); break;
            case IR_SHL:    print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" << "); print_operand(in->src2); break;
            case IR_SHR:    print_operand(in->dst); printf(" = "); print_operand(in->src1); printf(" >> "); print_operand(in->src2); break;
            case IR_NEG:    print_operand(in->dst); printf(" = -"); print_operand(in->src1); break;
            case IR_BITNOT: print_operand(in->dst); printf(" = ~"); print_operand(in->src1); break;
            case IR_NOT:    print_operand(in->dst); printf(" = !"); print_operand(in->src1); break;
            case IR_EQ:     print_operand(in->dst); printf(" = ("); print_operand(in->src1); printf(" == "); print_operand(in->src2); printf(")"); break;
            case IR_NE:     print_operand(in->dst); printf(" = ("); print_operand(in->src1); printf(" != "); print_operand(in->src2); printf(")"); break;
            case IR_LT:     print_operand(in->dst); printf(" = ("); print_operand(in->src1); printf(" < ");  print_operand(in->src2); printf(")"); break;
            case IR_LE:     print_operand(in->dst); printf(" = ("); print_operand(in->src1); printf(" <= "); print_operand(in->src2); printf(")"); break;
            case IR_JMP:    printf("jmp %s", in->src1.label); break;
            case IR_JZ:     printf("jz ");  print_operand(in->src1); printf(", %s", in->src2.label); break;
            case IR_JNZ:    printf("jnz "); print_operand(in->src1); printf(", %s", in->src2.label); break;
            case IR_ARG:    printf("arg[%d] ", in->aux); print_operand(in->src1); break;
            case IR_CALL:
                if (in->dst.kind != OP_NONE) { print_operand(in->dst); printf(" = "); }
                printf("call "); print_operand(in->src1); printf(" (nargs=%d)", in->aux); break;
            case IR_RET:
                printf("ret");
                if (in->src1.kind != OP_NONE) { printf(" "); print_operand(in->src1); }
                break;
            case IR_BSWAP16: print_operand(in->dst); printf(" = bswap16 "); print_operand(in->src1); break;
            case IR_BSWAP32: print_operand(in->dst); printf(" = bswap32 "); print_operand(in->src1); break;
            case IR_BSWAP64: print_operand(in->dst); printf(" = bswap64 "); print_operand(in->src1); break;
            default:
                break;
            }
            printf("\n");
        }
        printf("\n");
    }
}

static void remove_inst(IRFunc *fn, IRInst *inst) {
    if (inst->prev)
        inst->prev->next = inst->next;
    else
        fn->head = inst->next;

    if (inst->next)
        inst->next->prev = inst->prev;
    else
        fn->tail = inst->prev;
}

static bool has_side_effects(IROp op) {
    switch (op) {
    case IR_STORE:
    case IR_MEMZERO:
    case IR_MEMCPY:
    case IR_LABEL:
    case IR_JMP:
    case IR_JZ:
    case IR_JNZ:
    case IR_ARG:
    case IR_CALL:
    case IR_RET:
    case IR_VA_START:
    case IR_VA_ARG:
    case IR_DIV:
    case IR_MOD:
        return true;
    default:
        return false;
    }
}

static bool is_flonum(Type *ty) {
    return ty && (ty->kind == TY_FLOAT || ty->kind == TY_DOUBLE || ty->kind == TY_LDOUBLE);
}

// Treat integer-to-integer and pointer-to-integer casts of identical byte size as no-ops
static bool is_noop_cast(Type *dst, Type *src) {
    if (!dst || !src) return dst == src;
    if ((dst->kind == TY_BOOL) != (src->kind == TY_BOOL))
        return false;
    bool dst_int_or_ptr = (dst->kind != TY_FLOAT && dst->kind != TY_DOUBLE && dst->kind != TY_LDOUBLE);
    bool src_int_or_ptr = (src->kind != TY_FLOAT && src->kind != TY_DOUBLE && src->kind != TY_LDOUBLE);
    if (dst_int_or_ptr && src_int_or_ptr && dst->size == src->size)
        return true;
    return dst->kind == src->kind && dst->size == src->size;
}

// Pass A: Remove `memzero X` when immediately followed by a full-width store to X
static bool eliminate_redundant_memzero(IRFunc *fn) {
    bool changed = false;
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op != IR_MEMZERO)
            continue;
        Obj *var = in->src1.var;
        IRInst *n1 = in->next;
        IRInst *n2 = n1 ? n1->next : NULL;

        if (n1 && n1->op == IR_ADDR_LOCAL && n1->src1.var == var &&
            n2 && n2->op == IR_STORE &&
            n2->src1.kind == OP_TEMP && n2->src1.temp_id == n1->dst.temp_id &&
            n2->src2.ty && n2->src2.ty->size == var->ty->size) {
            remove_inst(fn, in);
            changed = true;
        }
    }
    return changed;
}

static Obj *get_local_obj(IRFunc *fn, int temp_id) {
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->dst.kind == OP_TEMP && in->dst.temp_id == temp_id) {
            if (in->op == IR_ADDR_LOCAL)
                return in->src1.var;
            return NULL;
        }
    }
    return NULL;
}

static int get_var_idx(Obj **vars, int *var_count, int max_vars, Obj *v) {
    if (!v) return -1;
    for (int i = 0; i < *var_count; i++)
        if (vars[i] == v) return i;
    if (*var_count < max_vars) {
        vars[*var_count] = v;
        return (*var_count)++;
    }
    return -1;
}

static bool same_value_repr(Type *a, Type *b) {
    if (!a || !b) return a == b;
    bool a_fp = (a->kind == TY_FLOAT || a->kind == TY_DOUBLE || a->kind == TY_LDOUBLE);
    bool b_fp = (b->kind == TY_FLOAT || b->kind == TY_DOUBLE || b->kind == TY_LDOUBLE);
    if (a_fp != b_fp) return false;
    return a->size == b->size && a->is_unsigned == b->is_unsigned &&
           (a->kind == TY_BOOL) == (b->kind == TY_BOOL);
}

static bool forward_local_stores(IRFunc *fn) {
    bool changed = false;
    int max_vars = 256;
    Obj **vars = calloc(max_vars, sizeof(Obj *));
    bool *escaped = calloc(max_vars, sizeof(bool));
    int var_count = 0;

    // 1. Collect all local Obj* referenced via IR_ADDR_LOCAL
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_ADDR_LOCAL) {
            int idx = get_var_idx(vars, &var_count, max_vars, in->src1.var);
            if (idx >= 0 && (in->src1.var->ty->kind == TY_STRUCT ||
                             in->src1.var->ty->kind == TY_UNION ||
                             in->src1.var->ty->kind == TY_ARRAY)) {
                escaped[idx] = true;
            }
        }
    }

    // 2. Escape analysis: a local escapes if its address is used outside direct load/store base
    for (IRInst *in = fn->head; in; in = in->next) {
        Obj *v1 = (in->src1.kind == OP_TEMP) ? get_local_obj(fn, in->src1.temp_id) : NULL;
        Obj *v2 = (in->src2.kind == OP_TEMP) ? get_local_obj(fn, in->src2.temp_id) : NULL;

        if (in->op == IR_LOAD && v1) {
            // Direct load from local address does not escape it
        } else if (in->op == IR_STORE && v1) {
            // Storing v2's address into memory escapes v2
            if (v2) {
                int idx2 = get_var_idx(vars, &var_count, max_vars, v2);
                if (idx2 >= 0) escaped[idx2] = true;
            }
        } else {
            if (v1) {
                int idx1 = get_var_idx(vars, &var_count, max_vars, v1);
                if (idx1 >= 0) escaped[idx1] = true;
            }
            if (v2) {
                int idx2 = get_var_idx(vars, &var_count, max_vars, v2);
                if (idx2 >= 0) escaped[idx2] = true;
            }
        }
    }

    // 3. Store-to-load and load-to-load forwarding within each basic block
    Operand *slot_val = calloc(max_vars, sizeof(Operand));

    for (IRInst *cur = fn->head; cur; cur = cur->next) {
        if (cur->op == IR_LABEL || cur->op == IR_JMP || cur->op == IR_JZ || cur->op == IR_JNZ || cur->op == IR_CALL) {
            memset(slot_val, 0, max_vars * sizeof(Operand));
            continue;
        }

        if (cur->op == IR_STORE && cur->src1.kind == OP_TEMP) {
            Obj *v = get_local_obj(fn, cur->src1.temp_id);
            int idx = get_var_idx(vars, &var_count, max_vars, v);
            if (idx >= 0 && !escaped[idx] && same_value_repr(cur->src2.ty, v->ty)) {
                slot_val[idx] = cur->src2;
            } else {
                // Unknown pointer write may clobber escaped locals
                for (int i = 0; i < var_count; i++)
                    if (escaped[i]) slot_val[i].kind = OP_NONE;
            }
        } else if (cur->op == IR_LOAD && cur->src1.kind == OP_TEMP) {
            Obj *v = get_local_obj(fn, cur->src1.temp_id);
            int idx = get_var_idx(vars, &var_count, max_vars, v);
            if (idx >= 0 && !escaped[idx]) {
                if (slot_val[idx].kind != OP_NONE && same_value_repr(slot_val[idx].ty, cur->dst.ty)) {
                    cur->op = IR_MOV;
                    cur->src1 = slot_val[idx];
                    changed = true;
                } else if (cur->dst.kind == OP_TEMP) {
                    slot_val[idx] = cur->dst;
                }
            }
        }
    }

    // 4. Recompute which locals are still loaded AFTER forwarding, and delete dead stores
    bool *still_loaded = calloc(max_vars, sizeof(bool));
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_LOAD && in->src1.kind == OP_TEMP) {
            Obj *v = get_local_obj(fn, in->src1.temp_id);
            int idx = get_var_idx(vars, &var_count, max_vars, v);
            if (idx >= 0) still_loaded[idx] = true;
        }
    }

    for (IRInst *cur = fn->head, *next; cur; cur = next) {
        next = cur->next;
        if (cur->op == IR_STORE && cur->src1.kind == OP_TEMP) {
            Obj *v = get_local_obj(fn, cur->src1.temp_id);
            int idx = get_var_idx(vars, &var_count, max_vars, v);
            if (idx >= 0 && !escaped[idx] && !still_loaded[idx]) {
                remove_inst(fn, cur);
                changed = true;
            }
        }
    }

    free(vars);
    free(escaped);
    free(still_loaded);
    free(slot_val);
    return changed;
}

// Pass C: Local Common Subexpression Elimination (CSE) within basic blocks
static bool operand_equal(Operand a, Operand b) {
    if (a.kind != b.kind) return false;
    switch (a.kind) {
    case OP_NONE:  return true;
    case OP_TEMP:  return a.temp_id == b.temp_id;
    case OP_IMM:   return a.ival == b.ival;
    case OP_FIMM:  return a.fval == b.fval;
    case OP_VAR:   return a.var == b.var;
    case OP_LABEL: return strcmp(a.label, b.label) == 0;
    default:       return false;
    }
}

static bool kills_available_loads(IROp op) {
    return op == IR_STORE || op == IR_MEMCPY || op == IR_MEMZERO ||
           op == IR_CALL  || op == IR_VA_START || op == IR_VA_ARG;
}

static bool local_cse(IRFunc *fn) {
    bool changed = false;

    for (IRInst *block_start = fn->head; block_start; ) {
        IRInst *block_end = block_start;
        while (block_end->next && block_end->next->op != IR_LABEL)
            block_end = block_end->next;

        // Compare pairs of pure instructions within [block_start, block_end]
        for (IRInst *a = block_start; a != block_end->next; a = a->next) {
            if (has_side_effects(a->op) ||
                a->op == IR_MOV || a->op == IR_IMM || a->op == IR_FIMM)
                continue;
            if (a->dst.kind != OP_TEMP)
                continue;

            for (IRInst *b = a->next; b != block_end->next; b = b->next) {
                if (a->op == IR_LOAD && kills_available_loads(b->op))
                    break;

                if (b->op == a->op &&
                    b->dst.kind == OP_TEMP &&
                    same_value_repr(b->dst.ty, a->dst.ty) &&
                    operand_equal(a->src1, b->src1) &&
                    operand_equal(a->src2, b->src2)) {
                    b->op = IR_MOV;
                    b->src1 = a->dst;
                    b->src2 = op_none();
                    changed = true;
                }
            }
        }

        block_start = block_end->next;
    }
    return changed;
}

static bool is_promotable_scalar(Type *ty) {
    if (!ty) return false;
    if (ty->kind == TY_STRUCT || ty->kind == TY_UNION ||
        ty->kind == TY_ARRAY  || ty->kind == TY_FUNC || ty->kind == TY_VOID)
        return false;
    if (ty->kind == TY_FLOAT || ty->kind == TY_DOUBLE || ty->kind == TY_LDOUBLE)
        return false;
    return ty->size <= 8;
}

static bool is_param_obj(IRFunc *fn, Obj *v) {
    for (Obj *p = fn->fn_obj->params; p; p = p->next) {
        if (p == v)
            return true;
    }
    return false;
}

static bool promote_locals_to_temps(IRFunc *fn) {
    int max_vars = 256;
    Obj **vars = calloc(max_vars, sizeof(Obj *));
    bool *disqualified = calloc(max_vars, sizeof(bool));
    int var_count = 0;

    // 1. Collect all local Obj* referenced via IR_ADDR_LOCAL or IR_MEMZERO
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_ADDR_LOCAL) {
            Obj *v = in->src1.var;
            int idx = get_var_idx(vars, &var_count, max_vars, v);
            if (idx >= 0) {
                if (!is_promotable_scalar(v->ty) || v->align > 16 || v == fn->fn_obj->va_area)
                    disqualified[idx] = true;
            }
        } else if (in->op == IR_MEMZERO) {
            int idx = get_var_idx(vars, &var_count, max_vars, in->src1.var);
            if (idx >= 0)
                disqualified[idx] = true;
        }
    }

    if (var_count == 0) {
        free(vars);
        free(disqualified);
        return false;
    }

    // 2. Escape & width check: disqualify if address is used outside full-width load/store
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_ADDR_LOCAL || in->op == IR_MEMZERO)
            continue;

        Obj *v1 = (in->src1.kind == OP_TEMP) ? get_local_obj(fn, in->src1.temp_id) : NULL;
        Obj *v2 = (in->src2.kind == OP_TEMP) ? get_local_obj(fn, in->src2.temp_id) : NULL;
        Obj *vd = (in->dst.kind == OP_TEMP)  ? get_local_obj(fn, in->dst.temp_id)  : NULL;

        if (in->op == IR_LOAD && v1) {
            int idx1 = get_var_idx(vars, &var_count, max_vars, v1);
            if (idx1 >= 0 && (!in->dst.ty || in->dst.ty->size != v1->ty->size))
                disqualified[idx1] = true;
        } else if (in->op == IR_STORE && v1) {
            int idx1 = get_var_idx(vars, &var_count, max_vars, v1);
            if (idx1 >= 0 && (!in->src2.ty || in->src2.ty->size != v1->ty->size))
                disqualified[idx1] = true;
            if (v2) {
                int idx2 = get_var_idx(vars, &var_count, max_vars, v2);
                if (idx2 >= 0) disqualified[idx2] = true;
            }
        } else {
            if (v1) {
                int idx1 = get_var_idx(vars, &var_count, max_vars, v1);
                if (idx1 >= 0) disqualified[idx1] = true;
            }
            if (v2) {
                int idx2 = get_var_idx(vars, &var_count, max_vars, v2);
                if (idx2 >= 0) disqualified[idx2] = true;
            }
        }

        if (vd) {
            int idxd = get_var_idx(vars, &var_count, max_vars, vd);
            if (idxd >= 0) disqualified[idxd] = true;
        }
    }

    // 3. Allocate a virtual temp for each promotable local
    int *var_temp = malloc(var_count * sizeof(int));
    int promoted_count = 0;
    for (int i = 0; i < var_count; i++) {
        if (!disqualified[i]) {
            var_temp[i] = fn->temp_count++;
            promoted_count++;
        } else {
            var_temp[i] = -1;
        }
    }

    if (promoted_count == 0) {
        free(vars);
        free(disqualified);
        free(var_temp);
        return false;
    }

    // 4. Insert entry initialization at the head of fn so every promoted temp is defined
    //    on all paths (from stack slot if parameter, or 0 otherwise).
    IRInst *orig_head = fn->head;
    IRInst *entry_head = NULL;
    IRInst *entry_tail = NULL;

    for (int i = 0; i < var_count; i++) {
        if (var_temp[i] == -1)
            continue;
        Obj *v = vars[i];
        Operand dst_op = { .kind = OP_TEMP, .ty = v->ty, .temp_id = var_temp[i] };

        if (is_param_obj(fn, v)) {
            Operand addr_op = { .kind = OP_TEMP, .ty = ptr_type, .temp_id = fn->temp_count++ };

            IRInst *a_inst = calloc(1, sizeof(IRInst));
            a_inst->op = IR_ADDR_LOCAL;
            a_inst->dst = addr_op;
            a_inst->src1 = op_var(v);

            IRInst *l_inst = calloc(1, sizeof(IRInst));
            l_inst->op = IR_LOAD;
            l_inst->dst = dst_op;
            l_inst->src1 = addr_op;

            a_inst->next = l_inst;
            l_inst->prev = a_inst;

            if (!entry_head) {
                entry_head = a_inst;
                entry_tail = l_inst;
            } else {
                entry_tail->next = a_inst;
                a_inst->prev = entry_tail;
                entry_tail = l_inst;
            }
        } else {
            IRInst *z_inst = calloc(1, sizeof(IRInst));
            z_inst->op = IR_IMM;
            z_inst->dst = dst_op;
            z_inst->src1 = op_imm(0, v->ty);

            if (!entry_head) {
                entry_head = entry_tail = z_inst;
            } else {
                entry_tail->next = z_inst;
                z_inst->prev = entry_tail;
                entry_tail = z_inst;
            }
        }
    }

    if (entry_tail) {
        entry_tail->next = orig_head;
        if (orig_head)
            orig_head->prev = entry_tail;
        else
            fn->tail = entry_tail;
        fn->head = entry_head;
    }

    // 5. Rewrite IR_LOAD and IR_STORE of promoted locals into IR_MOV / IR_CAST
    for (IRInst *in = orig_head; in; in = in->next) {
        if (in->op == IR_LOAD && in->src1.kind == OP_TEMP) {
            Obj *v = get_local_obj(fn, in->src1.temp_id);
            int idx = get_var_idx(vars, &var_count, max_vars, v);
            if (idx >= 0 && var_temp[idx] != -1) {
                Operand src_op = { .kind = OP_TEMP, .ty = v->ty, .temp_id = var_temp[idx] };
                bool need_cast = (in->dst.ty &&
                                  (in->dst.ty->is_unsigned != v->ty->is_unsigned ||
                                   (in->dst.ty->kind == TY_BOOL) != (v->ty->kind == TY_BOOL)));
                in->op = need_cast ? IR_CAST : IR_MOV;
                in->src1 = src_op;
                in->src2 = op_none();
            }
        } else if (in->op == IR_STORE && in->src1.kind == OP_TEMP) {
            Obj *v = get_local_obj(fn, in->src1.temp_id);
            int idx = get_var_idx(vars, &var_count, max_vars, v);
            if (idx >= 0 && var_temp[idx] != -1) {
                Operand dst_op = { .kind = OP_TEMP, .ty = v->ty, .temp_id = var_temp[idx] };
                bool need_cast = (in->src2.ty &&
                                  (in->src2.ty->is_unsigned != v->ty->is_unsigned ||
                                   (in->src2.ty->kind == TY_BOOL) != (v->ty->kind == TY_BOOL)));
                in->op = need_cast ? IR_CAST : IR_MOV;
                in->dst = dst_op;
                in->src1 = in->src2;
                in->src2 = op_none();
            }
        }
    }

    free(vars);
    free(disqualified);
    free(var_temp);
    return true;
}

// Returns n >= 0 if val == 2^n and n < max_bits, otherwise -1.
static int exact_log2_u64(int64_t val, int max_bits) {
    if (val <= 0)
        return -1;
    uint64_t u = (uint64_t)val;
    if ((u & (u - 1)) != 0)
        return -1;
    int shift = 0;
    while ((u >>= 1) != 0)
        shift++;
    return (shift < max_bits) ? shift : -1;
}

// Find the first non-label instruction at or after `lbl` in `fn`.
static IRInst *find_label_target(IRFunc *fn, const char *lbl) {
    if (!lbl)
        return NULL;
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_LABEL && in->src1.kind == OP_LABEL &&
            strcmp(in->src1.label, lbl) == 0) {
            IRInst *cur = in->next;
            while (cur && cur->op == IR_LABEL)
                cur = cur->next;
            return cur;
        }
    }
    return NULL;
}

// Return true if any IR_JMP, IR_JZ, or IR_JNZ in `fn` targets `lbl`.
static bool is_label_referenced(IRFunc *fn, const char *lbl) {
    if (!lbl)
        return false;
    for (IRInst *in = fn->head; in; in = in->next) {
        if (in->op == IR_JMP && in->src1.kind == OP_LABEL &&
            in->src1.label && strcmp(in->src1.label, lbl) == 0) {
            return true;
        }
        if ((in->op == IR_JZ || in->op == IR_JNZ) && in->src2.kind == OP_LABEL &&
            in->src2.label && strcmp(in->src2.label, lbl) == 0) {
            return true;
        }
    }
    return false;
}

void optimize_tac(IRFunc *ir_list, const OptConfig *opt) {
    if (!opt)
        return;

    for (IRFunc *fn = ir_list; fn; fn = fn->next) {
        if (opt->reg_alloc && opt->forward_stores) {
            promote_locals_to_temps(fn);
        }

        bool changed = true;
        while (changed) {
            changed = false;

            // Pass 1 & 2: No-op cast elimination + basic-block copy & constant propagation
            if (opt->copy_propagation) {
                for (IRInst *in = fn->head; in; in = in->next) {
                    if (in->op == IR_CAST && is_noop_cast(in->dst.ty, in->src1.ty)) {
                        in->op = IR_MOV;
                        changed = true;
                    }
                }

                Operand *val_map = calloc(fn->temp_count + 1, sizeof(Operand));

                for (IRInst *in = fn->head; in; in = in->next) {
                    if (in->op == IR_LABEL || in->op == IR_CALL) {
                        memset(val_map, 0, (fn->temp_count + 1) * sizeof(Operand));
                        continue;
                    }

                    if (in->src1.kind == OP_TEMP && val_map[in->src1.temp_id].kind != OP_NONE) {
                        Operand repl = val_map[in->src1.temp_id];
                        if (same_value_repr(in->src1.ty, repl.ty)) {
                            Type *orig_ty = in->src1.ty;
                            in->src1 = repl;
                            if (orig_ty) in->src1.ty = orig_ty;
                            changed = true;
                        }
                    }
                    if (in->src2.kind == OP_TEMP && val_map[in->src2.temp_id].kind != OP_NONE) {
                        Operand repl = val_map[in->src2.temp_id];
                        if (same_value_repr(in->src2.ty, repl.ty)) {
                            Type *orig_ty = in->src2.ty;
                            in->src2 = repl;
                            if (orig_ty) in->src2.ty = orig_ty;
                            changed = true;
                        }
                    }
                    if (in->dst.kind == OP_TEMP) {
                        if (in->op == IR_MOV || in->op == IR_IMM || in->op == IR_FIMM) {
                            val_map[in->dst.temp_id] = in->src1;
                        } else {
                            val_map[in->dst.temp_id].kind = OP_NONE;
                        }
                    }
                }
                free(val_map);
            }

            // Pass 3: Store-to-load forwarding for non-escaped local variables
            if (opt->forward_stores && forward_local_stores(fn)) {
                changed = true;
            }

            // Pass 4: Local Common Subexpression Elimination (CSE)
            if (opt->cse && local_cse(fn)) {
                changed = true;
            }

            // Pass 5: Constant folding on binary ops with two immediate operands
            if (opt->fold_constants) {
                for (IRInst *in = fn->head; in; in = in->next) {
                    if (in->src1.kind == OP_IMM &&
                        (in->op == IR_BSWAP16 || in->op == IR_BSWAP32 || in->op == IR_BSWAP64)) {
                        uint64_t v = (uint64_t)in->src1.ival;
                        uint64_t res = 0;
                        if (in->op == IR_BSWAP16) {
                            uint16_t x = (uint16_t)v;
                            res = (uint16_t)((x >> 8) | (x << 8));
                        } else if (in->op == IR_BSWAP32) {
                            uint32_t x = (uint32_t)v;
                            res = ((x & 0x000000FFu) << 24) |
                                  ((x & 0x0000FF00u) << 8)  |
                                  ((x & 0x00FF0000u) >> 8)  |
                                  ((x & 0xFF000000u) >> 24);
                        } else {
                            res = ((v & 0x00000000000000FFULL) << 56) |
                                  ((v & 0x000000000000FF00ULL) << 40) |
                                  ((v & 0x0000000000FF0000ULL) << 24) |
                                  ((v & 0x00000000FF000000ULL) << 8)  |
                                  ((v & 0x000000FF00000000ULL) >> 8)  |
                                  ((v & 0x0000FF0000000000ULL) >> 24) |
                                  ((v & 0x00FF000000000000ULL) >> 40) |
                                  ((v & 0xFF00000000000000ULL) >> 56);
                        }
                        in->op = IR_IMM;
                        in->src1 = op_imm((int64_t)res, in->dst.ty);
                        in->src2 = op_none();
                        changed = true;
                        continue;
                    } else if (in->src1.kind == OP_IMM && in->src2.kind == OP_IMM) {
                        int64_t a = in->src1.ival, b = in->src2.ival, res = 0;
                        bool folded = true;
                        switch (in->op) {
                        case IR_ADD: res = a + b; break;
                        case IR_SUB: res = a - b; break;
                        case IR_MUL: res = a * b; break;
                        case IR_DIV: if (b != 0) res = a / b; else folded = false; break;
                        case IR_MOD: if (b != 0) res = a % b; else folded = false; break;
                        case IR_EQ:  res = (a == b); break;
                        case IR_NE:  res = (a != b); break;
                        case IR_LT:  res = (a < b);  break;
                        case IR_LE:  res = (a <= b); break;
                        default:     folded = false; break;
                        }
                        if (folded) {
                            in->op = IR_IMM;
                            in->src1 = op_imm(res, in->dst.ty);
                            in->src2 = op_none();
                            changed = true;
                        }
                    }
                    if (in->op == IR_MUL && !is_flonum(in->src1.ty)) {
                        int max_bits = (in->src1.ty && in->src1.ty->size == 8) ? 64 : 32;
                        Operand var_op = {0};
                        int64_t imm = 0;
                        bool has_imm = false;

                        if (in->src2.kind == OP_IMM) {
                            var_op = in->src1;
                            imm = in->src2.ival;
                            has_imm = true;
                        } else if (in->src1.kind == OP_IMM) {
                            var_op = in->src2;
                            imm = in->src1.ival;
                            has_imm = true;
                        }

                        if (has_imm) {
                            if (imm == 0) {
                                in->op = IR_IMM;
                                in->src1 = op_imm(0, in->dst.ty);
                                in->src2 = op_none();
                                changed = true;
                            } else if (imm == 1) {
                                in->op = IR_MOV;
                                in->src1 = var_op;
                                in->src2 = op_none();
                                changed = true;
                            } else {
                                int shift = exact_log2_u64(imm, max_bits);
                                if (shift > 0) {
                                    in->op = IR_SHL;
                                    in->src1 = var_op;
                                    in->src2 = op_imm(shift, in->src2.ty ? in->src2.ty : ty_int);
                                    changed = true;
                                }
                            }
                        }
                    }

                    if ((in->op == IR_JZ || in->op == IR_JNZ) &&
                    (in->src1.kind == OP_IMM || in->src1.kind == OP_FIMM)) {
                        bool is_nonzero = (in->src1.kind == OP_IMM) ? (in->src1.ival != 0) : (in->src1.fval != 0.0);
                        bool take_branch = (in->op == IR_JNZ) ? is_nonzero : !is_nonzero;

                        if (take_branch) {
                            in->op = IR_JMP;
                            in->src1 = in->src2;
                            in->src2 = op_none();
                        } else {
                            remove_inst(fn, in);
                        }
                        changed = true;
                        continue;
                    }
                }
            }

            // Pass 6: Remove `memzero X` when immediately overwritten by a full store
            if (opt->elim_memzero && eliminate_redundant_memzero(fn)) {
                changed = true;
            }

            // Pass 7: Dead Code Elimination (remove pure instructions whose dst is never read)
            if (opt->dce) {
                int *use_count = calloc(fn->temp_count + 1, sizeof(int));
                for (IRInst *in = fn->head; in; in = in->next) {
                    if (in->src1.kind == OP_TEMP) use_count[in->src1.temp_id]++;
                    if (in->src2.kind == OP_TEMP) use_count[in->src2.temp_id]++;
                    if (in->dst.kind == OP_TEMP && in->op == IR_MEMCPY)
                        use_count[in->dst.temp_id]++;
                }

                for (IRInst *in = fn->head, *next; in; in = next) {
                    next = in->next;
                    if (!has_side_effects(in->op) &&
                        in->dst.kind == OP_TEMP &&
                        use_count[in->dst.temp_id] == 0) {
                        remove_inst(fn, in);
                        changed = true;
                    }
                }
                free(use_count);
            }

            // Pass 8: Remove duplicate consecutive returns
            for (IRInst *in = fn->head; in; ) {
                IRInst *next = in->next;
                if (in->op == IR_JMP && next && next->op == IR_LABEL &&
                    in->src1.kind == OP_LABEL && next->src1.kind == OP_LABEL &&
                    strcmp(in->src1.label, next->src1.label) == 0) {
                    remove_inst(fn, in);
                    changed = true;
                }
                in = next;
            }

            // Pass 9: Dead-code elimination after unconditional control transfer (JMP / RET)
            for (IRInst *in = fn->head; in; in = in->next) {
                if (in->op == IR_JMP || in->op == IR_RET) {
                    IRInst *cur = in->next;
                    while (cur && cur->op != IR_LABEL) {
                        IRInst *next = cur->next;
                        remove_inst(fn, cur);
                        changed = true;
                        cur = next;
                    }
                }
            }

            // Pass 10: Jump threading (jmp/jz/jnz .L1 where .L1: ... jmp .L2 -> .L2)
            for (IRInst *in = fn->head; in; in = in->next) {
                Operand *target_op = NULL;
                if (in->op == IR_JMP && in->src1.kind == OP_LABEL) {
                    target_op = &in->src1;
                } else if ((in->op == IR_JZ || in->op == IR_JNZ) && in->src2.kind == OP_LABEL) {
                    target_op = &in->src2;
                }
                if (!target_op)
                    continue;

                IRInst *dest = find_label_target(fn, target_op->label);
                if (dest && dest->op == IR_JMP && dest->src1.kind == OP_LABEL &&
                    strcmp(dest->src1.label, target_op->label) != 0) {
                    target_op->label = dest->src1.label;
                    changed = true;
                }
            }

            // Pass 11: Dead-label removal (merge blocks split only by unused labels)
            for (IRInst *in = fn->head; in; ) {
                IRInst *next = in->next;
                if (in->op == IR_LABEL && in->src1.kind == OP_LABEL &&
                    !is_label_referenced(fn, in->src1.label)) {
                    remove_inst(fn, in);
                    changed = true;
                }
                in = next;
            }
        }
    }
}