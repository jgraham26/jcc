#pragma once

#include "lexer.h"

typedef struct Type Type;
typedef struct Member Member;
typedef struct Obj Obj;
typedef struct Node Node;

typedef enum {
    TY_VOID,
    TY_BOOL,
    TY_CHAR,
    TY_SHORT,
    TY_INT,
    TY_LONG,
    TY_FLOAT,
    TY_DOUBLE,
    TY_LDOUBLE,
    TY_ENUM,
    TY_PTR,
    TY_FUNC,
    TY_ARRAY,
    TY_STRUCT,
    TY_UNION,
} TypeKind;

struct Type {
    TypeKind kind;
    int size;           // sizeof() value in bytes
    int align;          // Alignment in bytes
    bool is_unsigned;
    bool is_const;
    bool is_packed;

    // Pointer or Array
    Type *base;

    // Declaration name token
    Token *name;
    Token *name_pos;

    // Array
    int array_len;

    // Struct / Union
    Member *members;

    // Function type
    Type *return_ty;
    Type *params;
    bool is_variadic;
    Type *next;         // Next parameter in parameter list
};

struct Member {
Member *next;
    Type *ty;
    Token *tok;
    Token *name;
    int idx;
    int align;
    int offset;

    // Bitfield metadata
    bool is_bitfield;
    int bit_offset;     // Bit offset within the storage unit starting at `offset`
    int bit_width;      // Number of bits (0 for zero-width alignment directive)
};

typedef struct Relocation Relocation;
struct Relocation {
    Relocation *next;
    int offset;         // Byte offset within init_data where pointer sits
    char *label;        // Target global/string symbol name
    long addend;        // Constant offset added to target symbol (e.g. &arr[2] -> +8)
};

struct Obj {
    Obj *next;
    char *name;
    char *asm_name;
    Type *ty;
    bool is_local;
    int offset;
    int align;

    // Global variable or Function
    bool is_function;
    bool is_definition;
    bool is_static;
    bool is_extern;
    bool is_rodata;      // True for string literals (.section .rodata)

    // Global initializer payload
    char *init_data;     // Raw initialized bytes (NULL if zero-initialized -> .bss)
    Relocation *rel;     // Pointer relocations inside init_data

    // Function-specific fields
    Obj *params;
    Node *body;
    Obj *locals;
    int stack_size;

    Obj *va_area; // Non-NULL for variadic functions: 176-byte register save area
};


typedef enum {
    ND_NULL_EXPR,   // Do nothing
    ND_ADD,         // +
    ND_SUB,         // -
    ND_MUL,         // *
    ND_DIV,         // /
    ND_MOD,         // %
    ND_NEG,         // unary -
    ND_BITAND,      // &
    ND_BITOR,       // |
    ND_BITXOR,      // ^
    ND_BITNOT,      // ~
    ND_SHL,         // <<
    ND_SHR,         // >>
    ND_EQ,          // ==
    ND_NE,          // !=
    ND_LT,          // <
    ND_LE,          // <=
    ND_ASSIGN,      // =
    ND_COND,        // ?:
    ND_COMMA,       // ,
    ND_MEMBER,      // . (struct member access)
    ND_ADDR,        // unary &
    ND_DEREF,       // unary *
    ND_NOT,         // !
    ND_LOGAND,      // &&
    ND_LOGOR,       // ||
    ND_RETURN,      // "return"
    ND_IF,          // "if"
    ND_FOR,         // "for" or "while"
    ND_DO,          // "do"
    ND_SWITCH,      // "switch"
    ND_CASE,        // "case"
    ND_BLOCK,       // { ... }
    ND_GOTO,        // "goto"
    ND_LABEL,       // Labeled statement
    ND_FUNCALL,     // Function call
    ND_EXPR_STMT,   // Expression statement
    ND_STMT_EXPR,   // Statement expression ({ ... })
    ND_VAR,         // Variable
    ND_NUM,         // Integer or float literal
    ND_CAST,        // Type cast
    ND_MEMZERO,     // Zero-clear a stack variable before initialization
    ND_VA_START, // __builtin_va_start(ap, last)
    ND_VA_COPY,  // __builtin_va_copy(dest, src)
    ND_VA_ARG,   // __builtin_va_arg(ap, type)
    ND_BSWAP16,
    ND_BSWAP32,
    ND_BSWAP64,
} NodeKind;

struct Node {
    NodeKind kind;
    Node *next;
    Type *ty;           // Resolved C type of this expression
    Token *tok;         // Representative token for error reporting

    Node *lhs;
    Node *rhs;

    // "if", "for", "while", "do", "switch"
    Node *cond;
    Node *then;
    Node *els;
    Node *init;
    Node *inc;

    // "break" / "continue" target labels
    char *brk_label;
    char *cont_label;

    // Block or statement expression
    Node *body;

    // Struct member access
    Member *member;

    // Function call
    Type *func_ty;
    Node *args;

    // Goto or labeled statement
    char *label;
    char *unique_label;
    Node *goto_next;

    // Switch-case list
    Node *case_next;
    Node *default_case;
    int64_t val;        // Integer literal or case constant

    // Float literal
    long double fval;

    // Variable
    Obj *var;
};

typedef struct {
    bool is_typedef;
    bool is_static;
    bool is_extern;
    bool is_inline;
    bool is_tls;
    int align;
    bool is_packed;
    char *asm_name;
} VarAttr;

typedef struct VarScope VarScope;
struct VarScope {
    VarScope *next;
    char *name;
    Obj *var;
    Type *type_def;
    Type *enum_ty;
    int enum_val;
};

typedef struct TagScope TagScope;
struct TagScope {
    TagScope *next;
    char *name;
    Type *ty;
};

typedef struct Scope Scope;
struct Scope {
    Scope *next;
    VarScope *vars;
    TagScope *tags;
};

Obj *parse(Token *tok);
void print_ast(Node *node, int indent);
void print_type(Type *ty);

extern Type *ty_void, *ty_bool, *ty_char, *ty_short, *ty_int, *ty_long;
extern Type *ty_uchar, *ty_ushort, *ty_uint, *ty_ulong;
extern Type *ty_float, *ty_double, *ty_ldouble;