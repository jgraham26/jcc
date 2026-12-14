#pragma once

#include "parser.h"
#include "opt.h"

typedef enum {
    // Data movement & constants
    IR_IMM,         // dst = imm (int64_t)
    IR_FIMM,        // dst = fimm (long double)
    IR_MOV,         // dst = src1
    IR_CAST,        // dst = (dst.ty)src1

    // Memory & Addressing
    IR_ADDR_LOCAL,  // dst = &local_var (stack offset)
    IR_ADDR_GLOBAL, // dst = &global_var (symbol name)
    IR_LOAD,        // dst = *src1 (width = dst.ty->size)
    IR_STORE,       // *src1 = src2 (width = src2.ty->size)
    IR_MEMZERO,     // memset(&var, 0, var->ty->size)
    IR_MEMCPY,      // memcpy(dst_addr, src_addr, size)

    // Arithmetic & Bitwise: dst = src1 op src2
    IR_ADD,
    IR_SUB,
    IR_MUL,
    IR_DIV,
    IR_MOD,
    IR_BITAND,
    IR_BITOR,
    IR_BITXOR,
    IR_SHL,
    IR_SHR,

    // Unary: dst = op src1
    IR_NEG,
    IR_BITNOT,
    IR_NOT,         // Logical ! (dst = (src1 == 0) ? 1 : 0)

    // Comparisons: dst = (src1 cmp src2) ? 1 : 0
    IR_EQ,
    IR_NE,
    IR_LT,
    IR_LE,

    // Control Flow
    IR_LABEL,       // label:
    IR_JMP,         // goto label
    IR_JZ,          // if (src1 == 0) goto label
    IR_JNZ,         // if (src1 != 0) goto label

    // Functions
    IR_ARG,         // push/stage call argument src1 (index = arg_idx)
    IR_CALL,        // dst = call src1 (fn pointer/addr), nargs = imm
    IR_RET,         // return src1 (or void if src1.kind == OP_NONE)

    IR_VA_START, // src1 = ap (ptr to 24-byte struct), src2 = &va_area (ptr to 176-byte save area)
    IR_VA_ARG,   // dst = extracted value, src1 = ap (ptr to 24-byte struct), dst.ty = target type
    IR_BSWAP16,
    IR_BSWAP32,
    IR_BSWAP64,
} IROp;

typedef enum {
    OP_NONE,
    OP_TEMP,        // Virtual temporary t0, t1, ...
    OP_IMM,         // Immediate integer constant
    OP_FIMM,        // Immediate floating-point constant
    OP_VAR,         // Reference to Obj* (local or global symbol)
    OP_LABEL,       // Label name string
} OperandKind;

typedef struct {
    OperandKind kind;
    Type *ty;
    int temp_id;        // For OP_TEMP
    int64_t ival;       // For OP_IMM
    long double fval;   // For OP_FIMM
    Obj *var;           // For OP_VAR
    const char *label;  // For OP_LABEL
} Operand;

typedef struct IRInst IRInst;
struct IRInst {
    IROp op;
    Operand dst;
    Operand src1;
    Operand src2;
    int aux;            // Argument index (IR_ARG), arg count (IR_CALL), or byte size (IR_MEMCPY)
    Type *ret_ty;
    IRInst *next;
    IRInst *prev;
};

typedef struct IRFunc IRFunc;
struct IRFunc {
    Obj *fn_obj;        // Original function Obj* (contains name, params, locals, stack_size)
    IRInst *head;
    IRInst *tail;
    int temp_count;
    int label_count;
    int sret_offset;
    IRFunc *next;
};

IRFunc *ast_to_tac(Obj *globals);
void dump_tac(IRFunc *ir_list);
void optimize_tac(IRFunc *ir_list, const OptConfig *opt);