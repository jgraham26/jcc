#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "parser.h"

static Obj *locals;
static Obj *globals;
static Scope *scope = &(Scope){0};
static Obj *current_fn;
static Node *gotos;
static Node *labels;
static char *brk_label;
static char *cont_label;
static Node *current_switch;

#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"


Type *ty_void    = &(Type){TY_VOID, 1, 1};
Type *ty_bool    = &(Type){TY_BOOL, 1, 1};
Type *ty_char    = &(Type){TY_CHAR, 1, 1};
Type *ty_short   = &(Type){TY_SHORT, 2, 2};
Type *ty_int     = &(Type){TY_INT, 4, 4};
Type *ty_long    = &(Type){TY_LONG, 8, 8};
Type *ty_uchar   = &(Type){TY_CHAR, 1, 1, true};
Type *ty_ushort  = &(Type){TY_SHORT, 2, 2, true};
Type *ty_uint    = &(Type){TY_INT, 4, 4, true};
Type *ty_ulong   = &(Type){TY_LONG, 8, 8, true};
Type *ty_float   = &(Type){TY_FLOAT, 4, 4};
Type *ty_double  = &(Type){TY_DOUBLE, 8, 8};
Type *ty_ldouble = &(Type){TY_LDOUBLE, 16, 16};
Type *ty_va_list;

#pragma GCC diagnostic pop

static void error_tok(const Token *tok, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "%s:%d:%d: error: ", tok->filename, tok->line_no, tok->col_no);
    vfprintf(stderr, fmt, ap);
    fprintf(stderr, "\n");
    va_end(ap);
    exit(1);
}

static bool equal(const Token *tok, const char *op) {
    return strlen(op) == (size_t)tok->len && memcmp(tok->loc, op, tok->len) == 0;
}

static Token *skip(Token *tok, const char *op) {
    if (!equal(tok, op))
        error_tok(tok, "expected '%s'", op);
    return tok->next;
}

static bool consume(Token **rest, Token *tok, const char *str) {
    if (equal(tok, str)) {
        *rest = tok->next;
        return true;
    }
    *rest = tok;
    return false;
}

static int align_to(int n, int align) {
    return (n + align - 1) / align * align;
}

static char *new_unique_name(void) {
    static int id = 0;
    char *buf = malloc(32);
    snprintf(buf, 32, ".L..%d", id++);
    return buf;
}

static Type *new_type(TypeKind kind, int size, int align) {
    Type *ty = calloc(1, sizeof(Type));
    ty->kind = kind;
    ty->size = size;
    ty->align = align;
    return ty;
}

static Type *copy_type(Type *ty) {
    Type *ret = calloc(1, sizeof(Type));
    *ret = *ty;
    return ret;
}

static Type *pointer_to(Type *base) {
    Type *ty = new_type(TY_PTR, 8, 8);
    ty->base = base;
    ty->is_unsigned = true;
    return ty;
}

static Type *func_type(Type *return_ty) {
    Type *ty = new_type(TY_FUNC, 1, 1);
    ty->return_ty = return_ty;
    return ty;
}

static Type *array_of(Type *base, int len) {
    Type *ty = new_type(TY_ARRAY, base->size * len, base->align);
    ty->base = base;
    ty->array_len = len;
    return ty;
}

static Type *enum_type(void) {
    return new_type(TY_ENUM, 4, 4);
}

static Type *struct_type(void) {
    return new_type(TY_STRUCT, 0, 1);
}

static bool is_integer(Type *ty) {
    TypeKind k = ty->kind;
    return k == TY_BOOL || k == TY_CHAR || k == TY_SHORT ||
           k == TY_INT  || k == TY_LONG || k == TY_ENUM;
}

static bool is_flonum(Type *ty) {
    return ty->kind == TY_FLOAT || ty->kind == TY_DOUBLE || ty->kind == TY_LDOUBLE;
}

static bool is_numeric(Type *ty) {
    return is_integer(ty) || is_flonum(ty);
}

static Type *get_common_type(Type *ty1, Type *ty2) {
    if (ty1->base)
        return pointer_to(ty1->base);
    if (ty1->kind == TY_FUNC)
        return pointer_to(ty1);
    if (ty2->kind == TY_FUNC)
        return pointer_to(ty2);
    if (ty1->kind == TY_LDOUBLE || ty2->kind == TY_LDOUBLE)
        return ty_ldouble;
    if (ty1->kind == TY_DOUBLE || ty2->kind == TY_DOUBLE)
        return ty_double;
    if (ty1->kind == TY_FLOAT || ty2->kind == TY_FLOAT)
        return ty_float;

    if (ty1->size < 4) ty1 = ty_int;
    if (ty2->size < 4) ty2 = ty_int;

    if (ty1->size != ty2->size)
        return (ty1->size < ty2->size) ? ty2 : ty1;
    if (ty2->is_unsigned)
        return ty2;
    return ty1;
}

static Node *new_cast(Node *expr, Type *ty) {
    Node *node = calloc(1, sizeof(Node));
    node->kind = ND_CAST;
    node->tok = expr->tok;
    node->lhs = expr;
    node->ty = copy_type(ty);
    return node;
}

static void usual_arith_conv(Node **lhs, Node **rhs) {
    Type *ty = get_common_type((*lhs)->ty, (*rhs)->ty);
    *lhs = new_cast(*lhs, ty);
    *rhs = new_cast(*rhs, ty);
}

static void add_type(Node *node) {
    if (!node)
        return;

    add_type(node->lhs);
    add_type(node->rhs);
    add_type(node->cond);
    add_type(node->then);
    add_type(node->els);
    add_type(node->init);
    add_type(node->inc);

    for (Node *n = node->body; n; n = n->next)
        add_type(n);
    for (Node *n = node->args; n; n = n->next)
        add_type(n);

    if (node->ty)
        return;
    
    switch (node->kind) {
    case ND_NUM:
        node->ty = ty_int;
        return;
    case ND_ADD:
    case ND_SUB:
    case ND_MUL:
    case ND_DIV:
    case ND_MOD:
    case ND_BITAND:
    case ND_BITOR:
    case ND_BITXOR:
        usual_arith_conv(&node->lhs, &node->rhs);
        node->ty = node->lhs->ty;
        return;
    case ND_NEG: {
        Type *ty = get_common_type(ty_int, node->lhs->ty);
        node->lhs = new_cast(node->lhs, ty);
        node->ty = ty;
        return;
    }
    case ND_ASSIGN:
        if (node->lhs->ty->kind == TY_ARRAY)
            error_tok(node->lhs->tok, "not an lvalue");
        if (node->lhs->ty->kind != TY_STRUCT && node->lhs->ty->kind != TY_UNION)
            node->rhs = new_cast(node->rhs, node->lhs->ty);
        node->ty = node->lhs->ty;
        return;
    case ND_EQ:
    case ND_NE:
    case ND_LT:
    case ND_LE:
        usual_arith_conv(&node->lhs, &node->rhs);
        node->ty = ty_int;
        return;
    case ND_FUNCALL:
        node->ty = node->func_ty->return_ty;
        return;
    case ND_NOT:
    case ND_LOGOR:
    case ND_LOGAND:
        node->ty = ty_int;
        return;
    case ND_BITNOT:
    case ND_SHL:
    case ND_SHR:
        node->ty = node->lhs->ty;
        return;
    case ND_VAR:
        node->ty = node->var->ty;
        return;
    case ND_COND:
        if (node->then->ty->kind == TY_VOID || node->els->ty->kind == TY_VOID) {
            node->ty = ty_void;
        } else {
            usual_arith_conv(&node->then, &node->els);
            node->ty = node->then->ty;
        }
        return;
    case ND_COMMA:
        node->ty = node->rhs->ty;
        return;
    case ND_MEMBER:
        node->ty = node->member->ty;
        return;
    case ND_ADDR: {
        if (node->lhs->kind == ND_MEMBER && node->lhs->member->is_bitfield)
            error_tok(node->tok, "cannot take address of bitfield");

        Type *ty = node->lhs->ty;
        if (ty->kind == TY_ARRAY)
            node->ty = pointer_to(ty->base);
        else
            node->ty = pointer_to(ty);
        return;
    }
    case ND_DEREF:
        if (!node->lhs->ty->base)
            error_tok(node->tok, "invalid pointer dereference");
        if (node->lhs->ty->base->kind == TY_VOID)
            error_tok(node->tok, "dereferencing a void pointer");
        node->ty = node->lhs->ty->base;
        return;
    case ND_STMT_EXPR:
        if (node->body) {
            Node *stmt = node->body;
            while (stmt->next)
                stmt = stmt->next;
            if (stmt->kind == ND_EXPR_STMT) {
                node->ty = stmt->lhs->ty;
                return;
            }
        }
        node->ty = ty_void;
        return;
    default:
        return;
    }
}

static void enter_scope(void) {
    Scope *sc = calloc(1, sizeof(Scope));
    sc->next = scope;
    scope = sc;
}

static void leave_scope(void) {
    scope = scope->next;
}

static VarScope *find_var(const Token *tok) {
    for (Scope *sc = scope; sc; sc = sc->next)
        for (VarScope *sc2 = sc->vars; sc2; sc2 = sc2->next)
            if (strlen(sc2->name) == (size_t)tok->len &&
                strncmp(tok->loc, sc2->name, tok->len) == 0)
                return sc2;
    return NULL;
}

static Type *find_tag(const Token *tok) {
    for (Scope *sc = scope; sc; sc = sc->next)
        for (TagScope *sc2 = sc->tags; sc2; sc2 = sc2->next)
            if (strlen(sc2->name) == (size_t)tok->len &&
                strncmp(tok->loc, sc2->name, tok->len) == 0)
                return sc2->ty;
    return NULL;
}

static VarScope *push_scope(char *name) {
    VarScope *sc = calloc(1, sizeof(VarScope));
    sc->name = name;
    sc->next = scope->vars;
    scope->vars = sc;
    return sc;
}

static void push_tag_scope(Token *tok, Type *ty) {
    TagScope *sc = calloc(1, sizeof(TagScope));
    sc->name = strndup(tok->loc, tok->len);
    sc->ty = ty;
    sc->next = scope->tags;
    scope->tags = sc;
}

static Obj *new_var(char *name, Type *ty) {
    Obj *var = calloc(1, sizeof(Obj));
    var->name = name;
    var->ty = ty;
    var->align = ty->align;
    push_scope(name)->var = var;
    return var;
}

static Obj *new_lvar(char *name, Type *ty) {
    Obj *var = new_var(name, ty);
    var->is_local = true;
    var->next = locals;
    locals = var;
    return var;
}

static Obj *new_gvar(char *name, Type *ty) {
    Obj *var = new_var(name, ty);
    var->next = globals;
    globals = var;
    return var;
}

static char *get_ident(Token *tok) {
    if (tok->kind != TK_IDENT)
        error_tok(tok, "expected an identifier");
    return strndup(tok->loc, tok->len);
}

static Type *find_typedef(Token *tok) {
    if (tok->kind == TK_IDENT) {
        VarScope *sc = find_var(tok);
        if (sc)
            return sc->type_def;
    }
    return NULL;
}

static Node *new_node(NodeKind kind, Token *tok) {
    Node *node = calloc(1, sizeof(Node));
    node->kind = kind;
    node->tok = tok;
    return node;
}

static Node *new_binary(NodeKind kind, Node *lhs, Node *rhs, Token *tok) {
    Node *node = new_node(kind, tok);
    node->lhs = lhs;
    node->rhs = rhs;
    return node;
}

static Node *new_unary(NodeKind kind, Node *expr, Token *tok) {
    Node *node = new_node(kind, tok);
    node->lhs = expr;
    return node;
}

static Node *new_num(int64_t val, Token *tok) {
    Node *node = new_node(ND_NUM, tok);
    node->val = val;
    return node;
}

static Node *new_long(int64_t val, Token *tok) {
    Node *node = new_node(ND_NUM, tok);
    node->val = val;
    node->ty = ty_long;
    return node;
}

static Node *new_ulong(int64_t val, Token *tok) {
    Node *node = new_node(ND_NUM, tok);
    node->val = val;
    node->ty = ty_ulong;
    return node;
}

static Node *new_var_node(Obj *var, Token *tok) {
    Node *node = new_node(ND_VAR, tok);
    node->var = var;
    return node;
}

static Node *new_add(Node *lhs, Node *rhs, Token *tok) {
    add_type(lhs);
    add_type(rhs);

    if (is_numeric(lhs->ty) && is_numeric(rhs->ty))
        return new_binary(ND_ADD, lhs, rhs, tok);

    if (lhs->ty->base && rhs->ty->base)
        error_tok(tok, "invalid operands to '+'");

    // Canonicalize num + ptr -> ptr + num
    if (!lhs->ty->base && rhs->ty->base) {
        Node *tmp = lhs;
        lhs = rhs;
        rhs = tmp;
    }

    rhs = new_binary(ND_MUL, rhs, new_long(lhs->ty->base->size, tok), tok);
    return new_binary(ND_ADD, lhs, rhs, tok);
}

static Node *new_sub(Node *lhs, Node *rhs, Token *tok) {
    add_type(lhs);
    add_type(rhs);

    if (is_numeric(lhs->ty) && is_numeric(rhs->ty))
        return new_binary(ND_SUB, lhs, rhs, tok);

    // ptr - num
    if (lhs->ty->base && is_integer(rhs->ty)) {
        rhs = new_binary(ND_MUL, rhs, new_long(lhs->ty->base->size, tok), tok);
        add_type(rhs);
        Node *node = new_binary(ND_SUB, lhs, rhs, tok);
        node->ty = lhs->ty;
        return node;
    }

    // ptr - ptr (returns element count)
    if (lhs->ty->base && rhs->ty->base) {
        Node *node = new_binary(ND_SUB, lhs, rhs, tok);
        node->ty = ty_long;
        return new_binary(ND_DIV, node, new_num(lhs->ty->base->size, tok), tok);
    }

    error_tok(tok, "invalid operands to '-'");
    return NULL;
}

static void init_builtin_types(void) {
    // struct __va_elem { uint gp_offset; uint fp_offset; void *overflow_arg_area; void *reg_save_area; }
    Type *st = calloc(1, sizeof(Type));
    st->kind = TY_STRUCT;
    st->size = 24;
    st->align = 8;

    Member *m1 = calloc(1, sizeof(Member));
    m1->ty = ty_uint;
    m1->offset = 0;

    Member *m2 = calloc(1, sizeof(Member));
    m2->ty = ty_uint;
    m2->offset = 4;

    Member *m3 = calloc(1, sizeof(Member));
    m3->ty = pointer_to(ty_void);
    m3->offset = 8;

    Member *m4 = calloc(1, sizeof(Member));
    m4->ty = pointer_to(ty_void);
    m4->offset = 16;

    m1->next = m2;
    m2->next = m3;
    m3->next = m4;
    st->members = m1;

    ty_va_list = array_of(st, 1);

    // Push `__builtin_va_list` as a global typedef
    VarScope *sc = push_scope("__builtin_va_list");
    sc->type_def = ty_va_list;
}

static bool is_typename(Token *tok);
static Type *declspec(Token **rest, Token *tok, VarAttr *attr);
static Type *declarator(Token **rest, Token *tok, Type *ty, VarAttr *attr);
static Type *abstract_declarator(Token **rest, Token *tok, Type *ty);
static Type *typename_rule(Token **rest, Token *tok);
static Type *enum_specifier(Token **rest, Token *tok);
static Type *struct_decl(Token **rest, Token *tok);
static Type *union_decl(Token **rest, Token *tok);
static Type *type_suffix(Token **rest, Token *tok, Type *ty);
static Node *declaration(Token **rest, Token *tok, Type *basety, VarAttr *attr);
static Node *lvar_initializer(Token **rest, Token *tok, Obj *var);
static Node *compound_stmt(Token **rest, Token *tok);
static Node *stmt(Token **rest, Token *tok);
static Node *expr(Token **rest, Token *tok);
static int64_t const_expr(Token **rest, Token *tok);
static Node *assign(Token **rest, Token *tok);
static Node *conditional(Token **rest, Token *tok);
static Node *logor(Token **rest, Token *tok);
static Node *logand(Token **rest, Token *tok);
static Node *bitor_expr(Token **rest, Token *tok);
static Node *bitxor_expr(Token **rest, Token *tok);
static Node *bitand_expr(Token **rest, Token *tok);
static Node *equality(Token **rest, Token *tok);
static Node *relational(Token **rest, Token *tok);
static Node *shift(Token **rest, Token *tok);
static Node *add(Token **rest, Token *tok);
static Node *mul(Token **rest, Token *tok);
static Node *cast(Token **rest, Token *tok);
static Node *unary(Token **rest, Token *tok);
static Node *postfix(Token **rest, Token *tok);
static Node *primary(Token **rest, Token *tok);

static Type *typename(Token **rest, Token *tok) {
    Type *ty = declspec(&tok, tok, NULL);
    return abstract_declarator(rest, tok, ty);
}

static void skip_parens(Token **rest, Token *tok) {
    int depth = 0;
    while (tok->kind != TK_EOF) {
        if (equal(tok, "(")) {
            depth++;
        } else if (equal(tok, ")")) {
            depth--;
            if (depth == 0) {
                *rest = tok->next;
                return;
            }
        }
        tok = tok->next;
    }
    error_tok(tok, "unclosed '(' in attribute");
}

static bool is_attribute_kw(Token *tok) {
    return equal(tok, "__attribute__") || equal(tok, "__attribute");
}

static void parse_attribute_list(Token **rest, Token *tok, VarAttr *attr) {
    while (is_attribute_kw(tok)) {
        tok = skip(tok->next, "(");
        tok = skip(tok, "(");

        while (!equal(tok, ")")) {
            if (tok->kind == TK_EOF)
                error_tok(tok, "unclosed attribute list");

            // Strip optional leading/trailing `__` (e.g., `__packed__` -> `packed`)
            if (equal(tok, "packed") || equal(tok, "__packed__")) {
                if (attr)
                    attr->is_packed = true;
                tok = tok->next;
            } else if (equal(tok, "aligned") || equal(tok, "__aligned__")) {
                tok = tok->next;
                if (equal(tok, "(")) {
                    tok = tok->next;
                    int align = (int)const_expr(&tok, tok);
                    tok = skip(tok, ")");
                    if (attr && attr->align < align)
                        attr->align = align;
                } else if (attr && attr->align < 16) {
                    // Bare `__attribute__((aligned))` defaults to max big alignment (16 on x86-64)
                    attr->align = 16;
                }
            } else if (tok->kind == TK_IDENT) {
                // Consume unknown attribute identifier and any optional argument list `(...)`
                tok = tok->next;
                if (equal(tok, "("))
                    skip_parens(&tok, tok);
            } else {
                tok = tok->next;
            }

            if (!equal(tok, ","))
                break;
            tok = tok->next;
        }

        tok = skip(tok, ")");
        tok = skip(tok, ")");
    }
    *rest = tok;
}

static bool is_typename(Token *tok) {
    static const char *kw[] = {
        "void", "_Bool", "char", "short", "int", "long", "struct", "union",
        "typedef", "enum", "static", "extern", "signed", "unsigned",
        "const", "volatile", "inline", "restrict", "float", "double",
        "__restrict", "__restrict__", "__inline", "__inline__",
        "__volatile", "__volatile__", "__const", "__signed", "__signed__",
    };
    for (size_t i = 0; i < sizeof(kw) / sizeof(kw[0]); i++)
        if (equal(tok, kw[i]))
            return true;

    if (is_attribute_kw(tok) || equal(tok, "__extension__")) return true;
    return find_typedef(tok) != NULL;
}

static Type *declspec(Token **rest, Token *tok, VarAttr *attr) {
    enum {
        VOID     = 1 << 0,
        BOOL     = 1 << 2,
        CHAR     = 1 << 4,
        SHORT    = 1 << 6,
        INT      = 1 << 8,
        LONG     = 1 << 10,
        FLOAT    = 1 << 12,
        DOUBLE   = 1 << 14,
        OTHER    = 1 << 16,
        SIGNED   = 1 << 17,
        UNSIGNED = 1 << 18,
    };

    Type *ty = ty_int;
    int counter = 0;

    while (is_typename(tok)) {
        if (equal(tok, "__extension__")) {
            tok = tok->next;
            continue;
        }

        if (is_attribute_kw(tok)) {
            parse_attribute_list(&tok, tok, attr);
            continue;
        }

        // Storage class specifiers
        if (equal(tok, "typedef") || equal(tok, "static") || equal(tok, "extern")) {
            if (!attr)
                error_tok(tok, "storage class specifier is not allowed in this context");
            if (equal(tok, "typedef"))
                attr->is_typedef = true;
            else if (equal(tok, "static"))
                attr->is_static = true;
            else if (equal(tok, "extern"))
                attr->is_extern = true;
            tok = tok->next;
            continue;
        }

        // Qualifiers
        if (consume(&tok, tok, "const") || consume(&tok, tok, "volatile") ||
            consume(&tok, tok, "inline") || consume(&tok, tok, "restrict") ||
            consume(&tok, tok, "__restrict") || consume(&tok, tok, "__restrict__") ||
            consume(&tok, tok, "__inline") || consume(&tok, tok, "__inline__") ||
            consume(&tok, tok, "__volatile") || consume(&tok, tok, "__volatile__") ||
            consume(&tok, tok, "__const")) {
            continue;
        }

        // User-defined types (typedef, struct, union, enum)
        Type *ty2 = find_typedef(tok);
        if (equal(tok, "struct") || equal(tok, "union") || equal(tok, "enum") || ty2) {
            if (counter)
                break;

            if (equal(tok, "struct"))
                ty = struct_decl(&tok, tok->next);
            else if (equal(tok, "union"))
                ty = union_decl(&tok, tok->next);
            else if (equal(tok, "enum"))
                ty = enum_specifier(&tok, tok->next);
            else {
                ty = ty2;
                tok = tok->next;
            }
            counter += OTHER;
            continue;
        }

        // Built-in type keywords (accumulated as bitmask to allow `unsigned long long int`)
        if (equal(tok, "void"))          counter += VOID;
        else if (equal(tok, "_Bool"))    counter += BOOL;
        else if (equal(tok, "char"))     counter += CHAR;
        else if (equal(tok, "short"))    counter += SHORT;
        else if (equal(tok, "int"))      counter += INT;
        else if (equal(tok, "long"))     counter += LONG;
        else if (equal(tok, "float"))    counter += FLOAT;
        else if (equal(tok, "double"))   counter += DOUBLE;
        else if (equal(tok, "signed") || equal(tok, "__signed") || equal(tok, "__signed__")) counter |= SIGNED;
        else if (equal(tok, "unsigned")) counter |= UNSIGNED;
        else
            error_tok(tok, "internal error in declspec");

        switch (counter) {
        case VOID:
            ty = ty_void; break;
        case BOOL:
            ty = ty_bool; break;
        case CHAR:
        case SIGNED + CHAR:
            ty = ty_char; break;
        case UNSIGNED + CHAR:
            ty = ty_uchar; break;
        case SHORT:
        case SHORT + INT:
        case SIGNED + SHORT:
        case SIGNED + SHORT + INT:
            ty = ty_short; break;
        case UNSIGNED + SHORT:
        case UNSIGNED + SHORT + INT:
            ty = ty_ushort; break;
        case INT:
        case SIGNED:
        case SIGNED + INT:
            ty = ty_int; break;
        case UNSIGNED:
        case UNSIGNED + INT:
            ty = ty_uint; break;
        case LONG:
        case LONG + INT:
        case LONG + LONG:
        case LONG + LONG + INT:
        case SIGNED + LONG:
        case SIGNED + LONG + INT:
        case SIGNED + LONG + LONG:
        case SIGNED + LONG + LONG + INT:
            ty = ty_long; break;
        case UNSIGNED + LONG:
        case UNSIGNED + LONG + INT:
        case UNSIGNED + LONG + LONG:
        case UNSIGNED + LONG + LONG + INT:
            ty = ty_ulong; break;
        case FLOAT:
            ty = ty_float; break;
        case DOUBLE:
            ty = ty_double; break;
        case LONG + DOUBLE:
            ty = ty_ldouble; break;
        default:
            error_tok(tok, "invalid type combination");
        }

        tok = tok->next;
    }

    *rest = tok;
    return ty;
}

static Type *func_params(Token **rest, Token *tok, Type *ty) {
    if (equal(tok, "void") && equal(tok->next, ")")) {
        *rest = tok->next->next;
        return func_type(ty);
    }

    Type head = {0};
    Type *cur = &head;
    bool is_variadic = false;

    while (!equal(tok, ")")) {
        if (cur != &head)
            tok = skip(tok, ",");

        if (equal(tok, "...")) {
            is_variadic = true;
            tok = tok->next;
            skip(tok, ")");
            break;
        }

        Type *ty2 = declspec(&tok, tok, NULL);
        ty2 = declarator(&tok, tok, ty2, NULL);

        // C decays array parameters `int a[]` to pointers `int *a`
        if (ty2->kind == TY_ARRAY) {
            Token *name = ty2->name;
            ty2 = pointer_to(ty2->base);
            ty2->name = name;
        }

        cur = cur->next = copy_type(ty2);
    }

    ty = func_type(ty);
    ty->params = head.next;
    ty->is_variadic = is_variadic;
    *rest = tok->next;
    return ty;
}

// array-dimensions = const-expr? "]" type-suffix
static Type *array_dimensions(Token **rest, Token *tok, Type *ty) {
    if (equal(tok, "]")) {
        ty = type_suffix(rest, tok->next, ty);
        return array_of(ty, -1); // Unsized array (completed by initializer)
    }

    int64_t sz = const_expr(&tok, tok);
    tok = skip(tok, "]");
    ty = type_suffix(rest, tok, ty);
    return array_of(ty, (int)sz);
}

static Type *type_suffix(Token **rest, Token *tok, Type *ty) {
    if (equal(tok, "("))
        return func_params(rest, tok->next, ty);
    if (equal(tok, "["))
        return array_dimensions(rest, tok->next, ty);
    *rest = tok;
    return ty;
}

static bool is_asm_kw(Token *tok) {
    return equal(tok, "asm") || equal(tok, "__asm") || equal(tok, "__asm__");
}

// Parse GCC asm label: __asm__("symbol_name")
static char *parse_asm_label(Token **rest, Token *tok) {
    tok = tok->next; // consume asm / __asm / __asm__
    tok = skip(tok, "(");

    if (tok->kind != TK_STR)
        error_tok(tok, "expected string literal in asm label");

    // Concatenate adjacent string literals if present (e.g. __asm__("foo" "bar"))
    size_t total_len = 0;
    for (Token *t = tok; t->kind == TK_STR; t = t->next)
        total_len += t->str_len - 1;

    char *buf = malloc(total_len + 1);
    size_t pos = 0;
    while (tok->kind == TK_STR) {
        memcpy(buf + pos, tok->str, tok->str_len - 1);
        pos += tok->str_len - 1;
        tok = tok->next;
    }
    buf[pos] = '\0';

    *rest = skip(tok, ")");
    return buf;
}

static Type *declarator(Token **rest, Token *tok, Type *ty, VarAttr *attr) {
    while (consume(&tok, tok, "*")) {
        ty = pointer_to(ty);
        while (equal(tok, "const") || equal(tok, "volatile") || equal(tok, "restrict") ||
               equal(tok, "__restrict") || equal(tok, "__restrict__"))
            tok = tok->next;
    }

    if (is_attribute_kw(tok))
        parse_attribute_list(&tok, tok, attr);

    if (equal(tok, "(")) {
        Token *start = tok;
        Type dummy = {0};
        declarator(&tok, start->next, &dummy, NULL);
        tok = skip(tok, ")");
        ty = type_suffix(rest, tok, ty);
        return declarator(&tok, start->next, ty, attr);
    }

    Token *name = NULL;
    Token *name_pos = tok;

    if (tok->kind == TK_IDENT) {
        name = tok;
        tok = tok->next;
    }

    ty = type_suffix(&tok, tok, ty);
    while (is_attribute_kw(tok) || is_asm_kw(tok)) {
        if (is_attribute_kw(tok)) {
            parse_attribute_list(&tok, tok, attr);
        } else {
            char *label = parse_asm_label(&tok, tok);
            if (attr)
                attr->asm_name = label;
        }
    }

    ty->name = name;
    ty->name_pos = name_pos;
    *rest = tok;
    return ty;
}

static Type *abstract_declarator(Token **rest, Token *tok, Type *ty) {
    while (equal(tok, "*")) {
        ty = pointer_to(ty);
        tok = tok->next;
        while (equal(tok, "const") || equal(tok, "volatile") || equal(tok, "restrict") ||
               equal(tok, "__restrict") || equal(tok, "__restrict__"))
            tok = tok->next;
    }

    if (is_attribute_kw(tok))
        parse_attribute_list(&tok, tok, NULL);

    if (equal(tok, "(")) {
        Token *start = tok;
        Type dummy = {0};
        abstract_declarator(&tok, start->next, &dummy);
        tok = skip(tok, ")");
        ty = type_suffix(rest, tok, ty);
        return abstract_declarator(&tok, start->next, ty);
    }

    return type_suffix(rest, tok, ty);
}

static Type *typename_rule(Token **rest, Token *tok) {
    Type *ty = declspec(&tok, tok, NULL);
    return abstract_declarator(rest, tok, ty);
}

static Type *enum_specifier(Token **rest, Token *tok) {
    Type *ty = enum_type();
    Token *tag = NULL;
    if (tok->kind == TK_IDENT) {
        tag = tok;
        tok = tok->next;
    }

    if (tag && !equal(tok, "{")) {
        Type *ty2 = find_tag(tag);
        if (!ty2)
            error_tok(tag, "unknown enum type");
        if (ty2->kind != TY_ENUM)
            error_tok(tag, "not an enum tag");
        *rest = tok;
        return ty2;
    }

    tok = skip(tok, "{");
    int val = 0;
    while (!equal(tok, "}")) {
        char *name = get_ident(tok);
        tok = tok->next;

        if (equal(tok, "="))
            val = (int)const_expr(&tok, tok->next);

        VarScope *sc = push_scope(name);
        sc->enum_ty = ty;
        sc->enum_val = val++;

        if (!consume(&tok, tok, ","))
            break;
    }

    *rest = skip(tok, "}");
    if (tag)
        push_tag_scope(tag, ty);
    return ty;
}

static void struct_members(Token **rest, Token *tok, Type *ty) {
    Member head = {0};
    Member *cur = &head;
    int idx = 0;

    while (!equal(tok, "}")) {
        VarAttr attr = {0};
        Type *basety = declspec(&tok, tok, &attr);
        bool first = true;

        // Anonymous struct or union member (e.g. `struct { int x; };`)
        if ((basety->kind == TY_STRUCT || basety->kind == TY_UNION) && consume(&tok, tok, ";")) {
            Member *mem = calloc(1, sizeof(Member));
            mem->ty = basety;
            mem->idx = idx++;
            mem->align = attr.is_packed ? 1 : (attr.align ? attr.align : basety->align);
            cur = cur->next = mem;
            continue;
        }

        while (!consume(&tok, tok, ";")) {
            if (!first)
                tok = skip(tok, ",");
            first = false;

            VarAttr mem_attr = attr;
            Member *mem = calloc(1, sizeof(Member));
            mem->ty = declarator(&tok, tok, basety, &mem_attr);
            mem->name = mem->ty->name;
            mem->idx = idx++;

            if (consume(&tok, tok, ":")) {
                mem->is_bitfield = true;
                mem->bit_width = (int)const_expr(&tok, tok);
                if (mem->bit_width < 0 || mem->bit_width > mem->ty->size * 8)
                    error_tok(tok, "invalid bitfield width");
            }

            if (is_attribute_kw(tok))
                parse_attribute_list(&tok, tok, &mem_attr);

            mem->align = mem_attr.is_packed ? 1 : (mem_attr.align ? mem_attr.align : mem->ty->align);
            cur = cur->next = mem;
        }
    }

    *rest = tok->next;
    ty->members = head.next;
}

static Type *struct_union_decl(Token **rest, Token *tok) {
    VarAttr attr = {0};
    if (is_attribute_kw(tok))
        parse_attribute_list(&tok, tok, &attr);

    Token *tag = NULL;
    if (tok->kind == TK_IDENT) {
        tag = tok;
        tok = tok->next;
    }

    if (is_attribute_kw(tok))
        parse_attribute_list(&tok, tok, &attr);

    if (tag && !equal(tok, "{")) {
        *rest = tok;
        Type *ty = find_tag(tag);
        if (ty)
            return ty;

        ty = struct_type();
        ty->size = -1; // Incomplete forward-declared struct
        push_tag_scope(tag, ty);
        return ty;
    }

    tok = skip(tok, "{");
    Type *ty = struct_type();
    struct_members(&tok, tok, ty);

    // Parse trailing attributes after `}`: `struct S { ... } __attribute__((packed));`
    if (is_attribute_kw(tok))
        parse_attribute_list(&tok, tok, &attr);

    ty->is_packed = attr.is_packed;
    if (attr.align > ty->align)
        ty->align = attr.align;

    if (tag) {
        for (TagScope *sc = scope->tags; sc; sc = sc->next) {
            if (strlen(sc->name) == (size_t)tag->len &&
                strncmp(tag->loc, sc->name, tag->len) == 0) {
                *sc->ty = *ty;
                *rest = tok;
                return sc->ty;
            }
        }
        push_tag_scope(tag, ty);
    }

    *rest = tok;
    return ty;
}

static Type *struct_decl(Token **rest, Token *tok) {
    Type *ty = struct_union_decl(rest, tok);
    ty->kind = TY_STRUCT;

    if (ty->size < 0)
        return ty;

    int bits = 0;
    if (ty->is_packed && ty->align < 1)
        ty->align = 1;

    for (Member *mem = ty->members; mem; mem = mem->next) {
        int eff_align = ty->is_packed ? 1 : mem->align;

        if (mem->is_bitfield && mem->bit_width == 0) {
            bits = align_to(bits, eff_align * 8);
            continue;
        }

        if (mem->is_bitfield) {
            int sz = mem->ty->size;
            if (!ty->is_packed &&
                (bits / (sz * 8) != (bits + mem->bit_width - 1) / (sz * 8))) {
                bits = align_to(bits, sz * 8);
            }

            if (ty->is_packed) {
                mem->offset = bits / 8;
                mem->bit_offset = bits % 8;
            } else {
                mem->offset = (bits / (sz * 8)) * sz;
                mem->bit_offset = bits % (sz * 8);
            }
            bits += mem->bit_width;
        } else {
            bits = align_to(bits, eff_align * 8);
            mem->offset = bits / 8;
            bits += mem->ty->size * 8;
        }

        if (!ty->is_packed && ty->align < eff_align)
            ty->align = eff_align;
    }

    ty->size = align_to(bits, ty->align * 8) / 8;
    return ty;
}

static Type *union_decl(Token **rest, Token *tok) {
    Type *ty = struct_union_decl(rest, tok);
    ty->kind = TY_UNION;
    if (ty->size < 0)
        return ty;

    for (Member *mem = ty->members; mem; mem = mem->next) {
        if (ty->align < mem->ty->align)
            ty->align = mem->ty->align;
        if (ty->size < mem->ty->size)
            ty->size = mem->ty->size;
    }
    ty->size = align_to(ty->size, ty->align);
    return ty;
}

typedef struct Initializer Initializer;
struct Initializer {
    Initializer *next;
    Type *ty;
    Token *tok;
    bool is_flexible;
    Node *expr;             // Leaf expression
    Initializer **children; // Nested elements (arrays/structs)
};

typedef struct InitDesg InitDesg;
struct InitDesg {
    InitDesg *next;
    int idx;
    Member *member;
    Obj *var;
};

static Initializer *new_initializer(Type *ty, bool is_flexible) {
    Initializer *init = calloc(1, sizeof(Initializer));
    init->ty = ty;

    if (ty->kind == TY_ARRAY) {
        if (is_flexible && ty->size < 0) {
            init->is_flexible = true;
            return init;
        }
        init->children = calloc(ty->array_len, sizeof(Initializer *));
        for (int i = 0; i < ty->array_len; i++)
            init->children[i] = new_initializer(ty->base, false);
        return init;
    }

    if (ty->kind == TY_STRUCT || ty->kind == TY_UNION) {
        int len = 0;
        for (Member *mem = ty->members; mem; mem = mem->next)
            len++;
        init->children = calloc(len, sizeof(Initializer *));
        int idx = 0;
        for (Member *mem = ty->members; mem; mem = mem->next)
            init->children[idx++] = new_initializer(mem->ty, false);
        return init;
    }

    return init;
}

static void skip_excess_elements(Token **rest, Token *tok) {
    while (!equal(tok, "}")) {
        tok = skip(tok, ",");
        if (equal(tok, "{"))
            skip_excess_elements(&tok, tok->next);
        else
            assign(&tok, tok);
    }
    *rest = tok;
}

static void skip_init_element(Token **rest, Token *tok) {
    if (equal(tok, "{")) {
        int depth = 1;
        tok = tok->next;
        while (depth > 0 && tok->kind != TK_EOF) {
            if (equal(tok, "{")) depth++;
            else if (equal(tok, "}")) depth--;
            tok = tok->next;
        }
        *rest = tok;
        return;
    }
    assign(rest, tok);
}

static int count_array_init_elements(Token *tok, Type *ty) {
    (void)ty;
    int cur_idx = 0;
    int max_len = 0;

    while (!equal(tok, "}")) {
        if (cur_idx > 0 || max_len > 0)
            tok = skip(tok, ",");
        if (equal(tok, "}")) // Allow trailing comma `{ 1, 2, }`
            break;

        // Parse optional leading designator(s)
        if (equal(tok, "[")) {
            tok = tok->next;
            int64_t idx = const_expr(&tok, tok);
            if (equal(tok, "...")) {
                tok = tok->next;
                idx = const_expr(&tok, tok);
            }
            tok = skip(tok, "]");
            cur_idx = (int)idx;
            while (equal(tok, "[") || equal(tok, ".")) {
                if (equal(tok, "[")) {
                    tok = skip(tok->next, "]");
                } else {
                    tok = tok->next->next;
                }
            }
            consume(&tok, tok, "=");
        } else if (equal(tok, ".")) {
            while (equal(tok, "[") || equal(tok, ".")) {
                if (equal(tok, "[")) {
                    tok = tok->next;
                    const_expr(&tok, tok);
                    tok = skip(tok, "]");
                } else {
                    tok = tok->next->next;
                }
            }
            consume(&tok, tok, "=");
        }

        skip_init_element(&tok, tok);
        cur_idx++;
        if (cur_idx > max_len)
            max_len = cur_idx;
    }
    return max_len;
}

static void initializer2(Token **rest, Token *tok, Initializer *init);

static Member *find_designator_member(Type *ty, Token *tok, bool *is_anon_nested) {
    for (Member *mem = ty->members; mem; mem = mem->next) {
        if (mem->name) {
            if (mem->name->len == tok->len &&
                strncmp(mem->name->loc, tok->loc, tok->len) == 0) {
                *is_anon_nested = false;
                return mem;
            }
        } else if (mem->ty->kind == TY_STRUCT || mem->ty->kind == TY_UNION) {
            bool dummy = false;
            if (find_designator_member(mem->ty, tok, &dummy)) {
                *is_anon_nested = true;
                return mem;
            }
        }
    }
    return NULL;
}

// Parse chained designators (e.g., `.a[2].b = expr`) starting from `init`
static void designation(Token **rest, Token *tok, Initializer *init) {
    if (equal(tok, "[")) {
        if (init->ty->kind != TY_ARRAY)
            error_tok(tok, "array designator used on non-array type");
        tok = tok->next;
        int idx = (int)const_expr(&tok, tok);
        tok = skip(tok, "]");
        if (idx < 0 || idx >= init->ty->array_len)
            error_tok(tok, "array designator index out of bounds");
        designation(rest, tok, init->children[idx]);
        return;
    }

    if (equal(tok, ".")) {
        if (init->ty->kind != TY_STRUCT && init->ty->kind != TY_UNION)
            error_tok(tok, "field designator used on non-struct/union type");
        Token *field_tok = tok->next;
        if (field_tok->kind != TK_IDENT)
            error_tok(field_tok, "expected field name");

        bool is_anon = false;
        Member *mem = find_designator_member(init->ty, field_tok, &is_anon);
        if (!mem)
            error_tok(field_tok, "no such member");

        if (is_anon) {
            // Keep `tok` at `.field_tok` so the anonymous child struct/union resolves it
            designation(rest, tok, init->children[mem->idx]);
        } else {
            designation(rest, field_tok->next, init->children[mem->idx]);
        }
        return;
    }

    // Optional `=` before the initializer value (C99 requires `=`, older GCC allowed omitting it)
    consume(&tok, tok, "=");
    initializer2(rest, tok, init);
}

static void initializer2(Token **rest, Token *tok, Initializer *init) {
    // String literal initializing a char array: char s[] = "abc";
    if (init->ty->kind == TY_ARRAY && tok->kind == TK_STR) {
        if (init->is_flexible)
            *init = *new_initializer(array_of(init->ty->base, tok->str_len), false);

        int len = (init->ty->array_len < tok->str_len)
                  ? init->ty->array_len : tok->str_len;
        for (int i = 0; i < len; i++)
            init->children[i]->expr = new_num((unsigned char)tok->str[i], tok);
        *rest = tok->next;
        return;
    }

    // Array initializer
    if (init->ty->kind == TY_ARRAY) {
        bool has_brace = consume(&tok, tok, "{");
        if (init->is_flexible) {
            int len = count_array_init_elements(tok, init->ty);
            *init = *new_initializer(array_of(init->ty->base, len), false);
        }

        int i = 0;
        while (!equal(tok, "}")) {
            if (i > 0)
                tok = skip(tok, ",");
            if (equal(tok, "}")) // Trailing comma
                break;

            if (equal(tok, "[")) {
                tok = tok->next;
                int begin = (int)const_expr(&tok, tok);
                int end = begin;
                if (equal(tok, "...")) {
                    tok = tok->next;
                    end = (int)const_expr(&tok, tok);
                }
                tok = skip(tok, "]");

                if (begin < 0 || end >= init->ty->array_len || begin > end)
                    error_tok(tok, "array designator index out of bounds");

                if (begin == end) {
                    designation(&tok, tok, init->children[begin]);
                } else {
                    // GNU range designator `[begin ... end] = val`
                    consume(&tok, tok, "=");
                    Token *val_tok = tok;
                    for (int k = begin; k <= end; k++)
                        initializer2(&tok, val_tok, init->children[k]);
                }
                i = end + 1;
                continue;
            }

            if (i >= init->ty->array_len) {
                if (!has_brace)
                    break;
                skip_excess_elements(&tok, tok);
                break;
            }
            initializer2(&tok, tok, init->children[i++]);
        }

        if (has_brace)
            tok = skip(tok, "}");
        *rest = tok;
        return;
    }

    // Struct or Union initializer
    if (init->ty->kind == TY_STRUCT || init->ty->kind == TY_UNION) {
        if (equal(tok, "{")) {
            tok = tok->next;
            Member *mem = init->ty->members;
            bool first = true;

            while (!equal(tok, "}")) {
                if (!first)
                    tok = skip(tok, ",");
                first = false;
                if (equal(tok, "}")) // Trailing comma
                    break;

                if (equal(tok, ".")) {
                    Token *field_tok = tok->next;
                    if (field_tok->kind != TK_IDENT)
                        error_tok(field_tok, "expected field name");

                    bool is_anon = false;
                    mem = find_designator_member(init->ty, field_tok, &is_anon);
                    if (!mem)
                        error_tok(field_tok, "no such member");

                    if (is_anon)
                        designation(&tok, tok, init->children[mem->idx]);
                    else
                        designation(&tok, field_tok->next, init->children[mem->idx]);

                    mem = mem->next;
                    continue;
                }

                // Skip zero-width unnamed bitfields during positional initialization
                while (mem && mem->is_bitfield && mem->bit_width == 0)
                    mem = mem->next;

                if (!mem) {
                    skip_excess_elements(&tok, tok);
                    break;
                }

                initializer2(&tok, tok, init->children[mem->idx]);
                mem = mem->next;
            }

            *rest = skip(tok, "}");
            return;
        }

        // Struct/union initialized by an expression of the same type
        Node *expr = assign(rest, tok);
        add_type(expr);
        if (expr->ty->kind == init->ty->kind) {
            init->expr = expr;
            return;
        }
        error_tok(tok, "invalid struct/union initializer");
    }

    if (equal(tok, "{")) {
        initializer2(&tok, tok->next, init);
        *rest = skip(tok, "}");
        return;
    }

    init->expr = assign(rest, tok);
}

static Initializer *initializer(Token **rest, Token *tok, Type *ty, Type **new_ty) {
    Initializer *init = new_initializer(ty, true);
    initializer2(rest, tok, init);
    *new_ty = init->ty;
    return init;
}

static Node *init_desg_expr(InitDesg *desg, Token *tok) {
    if (desg->var)
        return new_var_node(desg->var, tok);

    if (desg->member) {
        Node *node = new_unary(ND_MEMBER, init_desg_expr(desg->next, tok), tok);
        node->member = desg->member;
        return node;
    }

    Node *lhs = init_desg_expr(desg->next, tok);
    Node *rhs = new_num(desg->idx, tok);
    return new_unary(ND_DEREF, new_add(lhs, rhs, tok), tok);
}

static bool has_init_value(Initializer *init) {
    if (!init)
        return false;
    if (init->expr)
        return true;
    if (init->ty->kind == TY_ARRAY) {
        for (int i = 0; i < init->ty->array_len; i++) {
            if (has_init_value(init->children[i]))
                return true;
        }
        return false;
    }
    if (init->ty->kind == TY_STRUCT || init->ty->kind == TY_UNION) {
        for (Member *mem = init->ty->members; mem; mem = mem->next) {
            if (has_init_value(init->children[mem->idx]))
                return true;
        }
        return false;
    }
    return false;
}

static Node *create_lvar_init(Initializer *init, Type *ty, InitDesg *desg, Token *tok) {
    if (ty->kind == TY_ARRAY) {
        Node *node = new_node(ND_NULL_EXPR, tok);
        for (int i = 0; i < ty->array_len; i++) {
            InitDesg desg2 = {desg, i, NULL, NULL};
            Node *rhs = create_lvar_init(init->children[i], ty->base, &desg2, tok);
            node = new_binary(ND_COMMA, node, rhs, tok);
        }
        return node;
    }

    if (ty->kind == TY_STRUCT && !init->expr) {
        Node *node = new_node(ND_NULL_EXPR, tok);
        for (Member *mem = ty->members; mem; mem = mem->next) {
            if (mem->is_bitfield && mem->bit_width == 0)
                continue;
            InitDesg desg2 = {desg, 0, mem, NULL};
            Node *rhs = create_lvar_init(init->children[mem->idx], mem->ty, &desg2, tok);
            node = new_binary(ND_COMMA, node, rhs, tok);
        }
        return node;
    }

    if (ty->kind == TY_UNION && !init->expr) {
        for (Member *mem = ty->members; mem; mem = mem->next) {
            if (has_init_value(init->children[mem->idx])) {
                InitDesg desg2 = {desg, 0, mem, NULL};
                return create_lvar_init(init->children[mem->idx], mem->ty, &desg2, tok);
            }
        }
        return new_node(ND_NULL_EXPR, tok);
    }

    if (!init->expr)
        return new_node(ND_NULL_EXPR, tok);

    Node *lhs = init_desg_expr(desg, tok);
    return new_binary(ND_ASSIGN, lhs, init->expr, tok);
}

static Node *lvar_initializer(Token **rest, Token *tok, Obj *var) {
    Initializer *init = initializer(rest, tok, var->ty, &var->ty);
    InitDesg desg = {NULL, 0, NULL, var};

    // Zero-initialize entire variable first so omitted elements become 0
    Node *lhs = new_node(ND_MEMZERO, tok);
    lhs->var = var;

    Node *rhs = create_lvar_init(init, var->ty, &desg, tok);
    return new_binary(ND_COMMA, lhs, rhs, tok);
}

static void gvar_initializer(Token **rest, Token *tok, Obj *var);

static Node *declaration(Token **rest, Token *tok, Type *basety, VarAttr *attr) {
    Node head = {0};
    Node *cur = &head;
    int i = 0;

    while (!equal(tok, ";")) {
        if (i++ > 0)
            tok = skip(tok, ",");

        VarAttr decl_attr = attr ? *attr : (VarAttr){0};
        Type *ty = declarator(&tok, tok, basety, &decl_attr);
        if (is_attribute_kw(tok))
            parse_attribute_list(&tok, tok, &decl_attr);
        if (ty->kind == TY_VOID)
            error_tok(tok, "variable declared void");
        if (!ty->name)
            error_tok(tok, "variable name omitted");

        if (decl_attr.is_static) {
            Obj *var = new_gvar(new_unique_name(), ty);
            if (decl_attr.align > var->align) var->align = decl_attr.align;
            var->is_definition = true;
            var->is_static = true;
            push_scope(get_ident(ty->name))->var = var;

            if (equal(tok, "="))
                gvar_initializer(&tok, tok->next, var);

            if (var->ty->size < 0)
                error_tok(ty->name, "variable has incomplete type");
            continue;
        }

        Obj *var = new_lvar(get_ident(ty->name), ty);
        if (decl_attr.align > var->align)
            var->align = decl_attr.align;
        if (equal(tok, "=")) {
            Node *expr = lvar_initializer(&tok, tok->next, var);
            cur = cur->next = new_unary(ND_EXPR_STMT, expr, tok);
        }

        if (var->ty->size < 0)
            error_tok(ty->name, "variable has incomplete type");
    }

    Node *node = new_node(ND_BLOCK, tok);
    node->body = head.next;
    *rest = tok->next;
    return node;
}


static void parse_typedef(Token **rest, Token *tok, Type *basety) {
    bool first = true;
    while (!consume(&tok, tok, ";")) {
        if (!first)
            tok = skip(tok, ",");
        first = false;

        Type *ty = declarator(&tok, tok, basety, NULL);
        if (!ty->name)
            error_tok(tok, "typedef name omitted");
        push_scope(get_ident(ty->name))->type_def = ty;
    }
    *rest = tok;
}

static Node *stmt(Token **rest, Token *tok) {
    // return expr? ";"
    if (equal(tok, "return")) {
        Node *node = new_node(ND_RETURN, tok);
        if (consume(rest, tok->next, ";"))
            return node;

        Node *exp = expr(&tok, tok->next);
        *rest = skip(tok, ";");
        add_type(exp);
        node->lhs = new_cast(exp, current_fn->ty->return_ty);
        return node;
    }

    // if "(" expr ")" stmt ("else" stmt)?
    if (equal(tok, "if")) {
        Node *node = new_node(ND_IF, tok);
        tok = skip(tok->next, "(");
        node->cond = expr(&tok, tok);
        tok = skip(tok, ")");
        node->then = stmt(&tok, tok);
        if (equal(tok, "else"))
            node->els = stmt(&tok, tok->next);
        *rest = tok;
        return node;
    }

    // switch "(" expr ")" stmt
    if (equal(tok, "switch")) {
        Node *node = new_node(ND_SWITCH, tok);
        tok = skip(tok->next, "(");
        node->cond = expr(&tok, tok);
        add_type(node->cond);
        if (is_integer(node->cond->ty) && node->cond->ty->size < 4)
            node->cond = new_cast(node->cond, ty_int);
        tok = skip(tok, ")");

        Node *sw = current_switch;
        current_switch = node;
        char *brk = brk_label;
        brk_label = node->brk_label = new_unique_name();

        node->then = stmt(rest, tok);

        current_switch = sw;
        brk_label = brk;
        return node;
    }

    // case const-expr ":" stmt
    if (equal(tok, "case")) {
        if (!current_switch)
            error_tok(tok, "stray case");

        Node *node = new_node(ND_CASE, tok);
        int64_t val = const_expr(&tok, tok->next);
        tok = skip(tok, ":");
        node->label = new_unique_name();
        node->lhs = stmt(rest, tok);
        node->val = val;
        node->case_next = current_switch->case_next;
        current_switch->case_next = node;
        return node;
    }

    // default ":" stmt
    if (equal(tok, "default")) {
        if (!current_switch)
            error_tok(tok, "stray default");

        Node *node = new_node(ND_CASE, tok);
        tok = skip(tok->next, ":");
        node->label = new_unique_name();
        node->lhs = stmt(rest, tok);
        current_switch->default_case = node;
        return node;
    }

    // for "(" expr-stmt? expr? ";" expr? ")" stmt
    if (equal(tok, "for")) {
        Node *node = new_node(ND_FOR, tok);
        tok = skip(tok->next, "(");

        enter_scope();
        char *brk = brk_label;
        char *cont = cont_label;
        brk_label = node->brk_label = new_unique_name();
        cont_label = node->cont_label = new_unique_name();

        if (is_typename(tok)) {
            Type *basety = declspec(&tok, tok, NULL);
            node->init = declaration(&tok, tok, basety, NULL);
        } else if (!equal(tok, ";")) {
            node->init = new_unary(ND_EXPR_STMT, expr(&tok, tok), tok);
            tok = skip(tok, ";");
        } else {
            tok = tok->next;
        }

        if (!equal(tok, ";"))
            node->cond = expr(&tok, tok);
        tok = skip(tok, ";");

        if (!equal(tok, ")"))
            node->inc = expr(&tok, tok);
        tok = skip(tok, ")");

        node->then = stmt(rest, tok);
        leave_scope();
        brk_label = brk;
        cont_label = cont;
        return node;
    }

    // while "(" expr ")" stmt
    if (equal(tok, "while")) {
        Node *node = new_node(ND_FOR, tok);
        tok = skip(tok->next, "(");
        node->cond = expr(&tok, tok);
        tok = skip(tok, ")");

        char *brk = brk_label;
        char *cont = cont_label;
        brk_label = node->brk_label = new_unique_name();
        cont_label = node->cont_label = new_unique_name();

        node->then = stmt(rest, tok);
        brk_label = brk;
        cont_label = cont;
        return node;
    }

    // do stmt "while" "(" expr ")" ";"
    if (equal(tok, "do")) {
        Node *node = new_node(ND_DO, tok);
        char *brk = brk_label;
        char *cont = cont_label;
        brk_label = node->brk_label = new_unique_name();
        cont_label = node->cont_label = new_unique_name();

        node->then = stmt(&tok, tok->next);
        brk_label = brk;
        cont_label = cont;

        tok = skip(tok, "while");
        tok = skip(tok, "(");
        node->cond = expr(&tok, tok);
        tok = skip(tok, ")");
        *rest = skip(tok, ";");
        return node;
    }

    // break ";"
    if (equal(tok, "break")) {
        if (!brk_label)
            error_tok(tok, "stray break");
        Node *node = new_node(ND_GOTO, tok);
        node->unique_label = brk_label;
        *rest = skip(tok->next, ";");
        return node;
    }

    // continue ";"
    if (equal(tok, "continue")) {
        if (!cont_label)
            error_tok(tok, "stray continue");
        Node *node = new_node(ND_GOTO, tok);
        node->unique_label = cont_label;
        *rest = skip(tok->next, ";");
        return node;
    }

    // goto ident ";"
    if (equal(tok, "goto")) {
        Node *node = new_node(ND_GOTO, tok);
        node->label = get_ident(tok->next);
        node->goto_next = gotos;
        gotos = node;
        *rest = skip(tok->next->next, ";");
        return node;
    }

    // ident ":" stmt
    if (tok->kind == TK_IDENT && equal(tok->next, ":")) {
        Node *node = new_node(ND_LABEL, tok);
        node->label = strndup(tok->loc, tok->len);
        node->unique_label = new_unique_name();
        node->lhs = stmt(rest, tok->next->next);
        node->goto_next = labels;
        labels = node;
        return node;
    }

    // "{" compound-stmt
    if (equal(tok, "{"))
        return compound_stmt(rest, tok->next);

    // Empty statement ";"
    if (equal(tok, ";")) {
        *rest = tok->next;
        return new_node(ND_BLOCK, tok);
    }

    // Expression statement
    Node *node = new_unary(ND_EXPR_STMT, expr(&tok, tok), tok);
    *rest = skip(tok, ";");
    return node;
}

static Node *compound_stmt(Token **rest, Token *tok) {
    Node *node = new_node(ND_BLOCK, tok);
    Node head = {0};
    Node *cur = &head;

    enter_scope();

    while (!equal(tok, "}")) {
        if (is_typename(tok) && !equal(tok->next, ":")) {
            VarAttr attr = {0};
            Type *basety = declspec(&tok, tok, &attr);

            if (attr.is_typedef) {
                parse_typedef(&tok, tok, basety);
                continue;
            }
            if (equal(tok, ";")) {
                tok = tok->next;
                continue;
            }
            cur = cur->next = declaration(&tok, tok, basety, &attr);
        } else {
            cur = cur->next = stmt(&tok, tok);
        }
        add_type(cur);
    }

    leave_scope();

    node->body = head.next;
    *rest = tok->next;
    return node;
}

static Node *expr(Token **rest, Token *tok) {
    Node *node = assign(&tok, tok);
    if (equal(tok, ","))
        return new_binary(ND_COMMA, node, expr(rest, tok->next), tok);
    *rest = tok;
    return node;
}

static Node *to_assign(Node *binary) {
    add_type(binary->lhs);
    add_type(binary->rhs);
    Token *tok = binary->tok;

    if (binary->lhs->kind == ND_MEMBER && binary->lhs->member->is_bitfield) {
        Node *struct_obj = binary->lhs->lhs;
        Member *mem = binary->lhs->member;

        Obj *var = new_lvar("", pointer_to(struct_obj->ty));
        Node *expr1 = new_binary(ND_ASSIGN, new_var_node(var, tok),
                                 new_unary(ND_ADDR, struct_obj, tok), tok);

        Node *lhs_mem = new_unary(ND_MEMBER, new_unary(ND_DEREF, new_var_node(var, tok), tok), tok);
        lhs_mem->member = mem;

        Node *rhs_mem = new_unary(ND_MEMBER, new_unary(ND_DEREF, new_var_node(var, tok), tok), tok);
        rhs_mem->member = mem;

        Node *expr2 = new_binary(ND_ASSIGN, lhs_mem,
                                 new_binary(binary->kind, rhs_mem, binary->rhs, tok), tok);
        return new_binary(ND_COMMA, expr1, expr2, tok);
    }

    Obj *var = new_lvar("", pointer_to(binary->lhs->ty));
    Node *expr1 = new_binary(ND_ASSIGN, new_var_node(var, tok),
                             new_unary(ND_ADDR, binary->lhs, tok), tok);
    Node *expr2 = new_binary(ND_ASSIGN,
                             new_unary(ND_DEREF, new_var_node(var, tok), tok),
                             new_binary(binary->kind,
                                        new_unary(ND_DEREF, new_var_node(var, tok), tok),
                                        binary->rhs, tok),
                             tok);
    return new_binary(ND_COMMA, expr1, expr2, tok);
}

static Node *assign(Token **rest, Token *tok) {
    Node *node = conditional(&tok, tok);

    if (equal(tok, "="))
        return new_binary(ND_ASSIGN, node, assign(rest, tok->next), tok);
    if (equal(tok, "+="))
        return to_assign(new_add(node, assign(rest, tok->next), tok));
    if (equal(tok, "-="))
        return to_assign(new_sub(node, assign(rest, tok->next), tok));
    if (equal(tok, "*="))
        return to_assign(new_binary(ND_MUL, node, assign(rest, tok->next), tok));
    if (equal(tok, "/="))
        return to_assign(new_binary(ND_DIV, node, assign(rest, tok->next), tok));
    if (equal(tok, "%="))
        return to_assign(new_binary(ND_MOD, node, assign(rest, tok->next), tok));
    if (equal(tok, "&="))
        return to_assign(new_binary(ND_BITAND, node, assign(rest, tok->next), tok));
    if (equal(tok, "|="))
        return to_assign(new_binary(ND_BITOR, node, assign(rest, tok->next), tok));
    if (equal(tok, "^="))
        return to_assign(new_binary(ND_BITXOR, node, assign(rest, tok->next), tok));
    if (equal(tok, "<<="))
        return to_assign(new_binary(ND_SHL, node, assign(rest, tok->next), tok));
    if (equal(tok, ">>="))
        return to_assign(new_binary(ND_SHR, node, assign(rest, tok->next), tok));

    *rest = tok;
    return node;
}

static Node *conditional(Token **rest, Token *tok) {
    Node *cond = logor(&tok, tok);
    if (!equal(tok, "?")) {
        *rest = tok;
        return cond;
    }

    Node *node = new_node(ND_COND, tok);
    node->cond = cond;
    node->then = expr(&tok, tok->next);
    tok = skip(tok, ":");
    node->els = conditional(rest, tok);
    return node;
}

static Node *logor(Token **rest, Token *tok) {
    Node *node = logand(&tok, tok);
    while (equal(tok, "||")) {
        Token *start = tok;
        node = new_binary(ND_LOGOR, node, logand(&tok, tok->next), start);
    }
    *rest = tok;
    return node;
}

static Node *logand(Token **rest, Token *tok) {
    Node *node = bitor_expr(&tok, tok);
    while (equal(tok, "&&")) {
        Token *start = tok;
        node = new_binary(ND_LOGAND, node, bitor_expr(&tok, tok->next), start);
    }
    *rest = tok;
    return node;
}

static Node *bitor_expr(Token **rest, Token *tok) {
    Node *node = bitxor_expr(&tok, tok);
    while (equal(tok, "|")) {
        Token *start = tok;
        node = new_binary(ND_BITOR, node, bitxor_expr(&tok, tok->next), start);
    }
    *rest = tok;
    return node;
}

static Node *bitxor_expr(Token **rest, Token *tok) {
    Node *node = bitand_expr(&tok, tok);
    while (equal(tok, "^")) {
        Token *start = tok;
        node = new_binary(ND_BITXOR, node, bitand_expr(&tok, tok->next), start);
    }
    *rest = tok;
    return node;
}

static Node *bitand_expr(Token **rest, Token *tok) {
    Node *node = equality(&tok, tok);
    while (equal(tok, "&")) {
        Token *start = tok;
        node = new_binary(ND_BITAND, node, equality(&tok, tok->next), start);
    }
    *rest = tok;
    return node;
}

static Node *equality(Token **rest, Token *tok) {
    Node *node = relational(&tok, tok);
    for (;;) {
        Token *start = tok;
        if (equal(tok, "==")) {
            node = new_binary(ND_EQ, node, relational(&tok, tok->next), start);
            continue;
        }
        if (equal(tok, "!=")) {
            node = new_binary(ND_NE, node, relational(&tok, tok->next), start);
            continue;
        }
        *rest = tok;
        return node;
    }
}

static Node *relational(Token **rest, Token *tok) {
    Node *node = shift(&tok, tok);
    for (;;) {
        Token *start = tok;
        if (equal(tok, "<")) {
            node = new_binary(ND_LT, node, shift(&tok, tok->next), start);
            continue;
        }
        if (equal(tok, "<=")) {
            node = new_binary(ND_LE, node, shift(&tok, tok->next), start);
            continue;
        }
        if (equal(tok, ">")) {
            node = new_binary(ND_LT, shift(&tok, tok->next), node, start);
            continue;
        }
        if (equal(tok, ">=")) {
            node = new_binary(ND_LE, shift(&tok, tok->next), node, start);
            continue;
        }
        *rest = tok;
        return node;
    }
}

static Node *shift(Token **rest, Token *tok) {
    Node *node = add(&tok, tok);
    for (;;) {
        Token *start = tok;
        if (equal(tok, "<<")) {
            node = new_binary(ND_SHL, node, add(&tok, tok->next), start);
            continue;
        }
        if (equal(tok, ">>")) {
            node = new_binary(ND_SHR, node, add(&tok, tok->next), start);
            continue;
        }
        *rest = tok;
        return node;
    }
}

static Node *add(Token **rest, Token *tok) {
    Node *node = mul(&tok, tok);
    for (;;) {
        Token *start = tok;
        if (equal(tok, "+")) {
            node = new_add(node, mul(&tok, tok->next), start);
            continue;
        }
        if (equal(tok, "-")) {
            node = new_sub(node, mul(&tok, tok->next), start);
            continue;
        }
        *rest = tok;
        return node;
    }
}

static Node *mul(Token **rest, Token *tok) {
    Node *node = cast(&tok, tok);
    for (;;) {
        Token *start = tok;
        if (equal(tok, "*")) {
            node = new_binary(ND_MUL, node, cast(&tok, tok->next), start);
            continue;
        }
        if (equal(tok, "/")) {
            node = new_binary(ND_DIV, node, cast(&tok, tok->next), start);
            continue;
        }
        if (equal(tok, "%")) {
            node = new_binary(ND_MOD, node, cast(&tok, tok->next), start);
            continue;
        }
        *rest = tok;
        return node;
    }
}

static Node *cast(Token **rest, Token *tok) {
    if (equal(tok, "(") && is_typename(tok->next)) {
        Token *start = tok;
        Type *ty = typename_rule(&tok, tok->next);
        tok = skip(tok, ")");

        // Compound literal: (struct Foo){1, 2}
        if (equal(tok, "{"))
            return unary(rest, start);

        Node *node = new_cast(cast(rest, tok), ty);
        node->tok = start;
        return node;
    }
    return unary(rest, tok);
}

static Node *unary(Token **rest, Token *tok) {
    if (equal(tok, "+"))
        return cast(rest, tok->next);
    if (equal(tok, "-"))
        return new_unary(ND_NEG, cast(rest, tok->next), tok);
    if (equal(tok, "&"))
        return new_unary(ND_ADDR, cast(rest, tok->next), tok);
    if (equal(tok, "*"))
        return new_unary(ND_DEREF, cast(rest, tok->next), tok);
    if (equal(tok, "!"))
        return new_unary(ND_NOT, cast(rest, tok->next), tok);
    if (equal(tok, "~"))
        return new_unary(ND_BITNOT, cast(rest, tok->next), tok);

    // Pre-increment / pre-decrement: ++i -> i += 1
    if (equal(tok, "++"))
        return to_assign(new_add(unary(rest, tok->next), new_num(1, tok), tok));
    if (equal(tok, "--"))
        return to_assign(new_sub(unary(rest, tok->next), new_num(1, tok), tok));

    return postfix(rest, tok);
}

// Recursively wrap `lhs` in intermediate ND_MEMBER nodes if `tok` lives inside
// an anonymous struct or union member. Returns NULL if not found.
static Node *struct_ref_rec(Node *lhs, Type *ty, Token *tok) {
    for (Member *mem = ty->members; mem; mem = mem->next) {
        if (mem->name) {
            if (mem->name->len == tok->len &&
                strncmp(mem->name->loc, tok->loc, tok->len) == 0) {
                Node *node = new_unary(ND_MEMBER, lhs, tok);
                node->member = mem;
                return node;
            }
            continue;
        }

        // Anonymous struct or union member (`mem->name == NULL`)
        if (mem->ty->kind == TY_STRUCT || mem->ty->kind == TY_UNION) {
            Node *sub_lhs = new_unary(ND_MEMBER, lhs, tok);
            sub_lhs->member = mem;
            sub_lhs->ty = mem->ty;

            Node *found = struct_ref_rec(sub_lhs, mem->ty, tok);
            if (found)
                return found;
        }
    }
    return NULL;
}

static Node *struct_ref(Node *lhs, Token *tok) {
    add_type(lhs);
    if (lhs->ty->kind != TY_STRUCT && lhs->ty->kind != TY_UNION)
        error_tok(lhs->tok, "not a struct nor a union");

    Node *node = struct_ref_rec(lhs, lhs->ty, tok);
    if (!node)
        error_tok(tok, "no such member");
    return node;
}

// Postfix increment: i++ -> (typeof(i))((i += 1) - 1)
static Node *new_inc_dec(Node *node, Token *tok, int addend) {
    add_type(node);
    return new_cast(new_add(to_assign(new_add(node, new_num(addend, tok), tok)),
                            new_num(-addend, tok), tok),
                    node->ty);
}

static Node *funcall(Token **rest, Token *tok, Node *fn) {
    add_type(fn);
    if (fn->ty->kind != TY_FUNC &&
        !(fn->ty->kind == TY_PTR && fn->ty->base->kind == TY_FUNC))
        error_tok(fn->tok, "not a function");

    Type *ty = (fn->ty->kind == TY_FUNC) ? fn->ty : fn->ty->base;
    Type *param_ty = ty->params;

    Node head = {0};
    Node *cur = &head;

    while (!equal(tok, ")")) {
        if (cur != &head)
            tok = skip(tok, ",");

        Node *arg = assign(&tok, tok);
        add_type(arg);

        if (param_ty) {
            if (param_ty->kind != TY_STRUCT && param_ty->kind != TY_UNION)
                arg = new_cast(arg, param_ty);
            param_ty = param_ty->next;
        } else if (arg->ty->kind == TY_FLOAT) {
            // Default argument promotions for variadic functions
            arg = new_cast(arg, ty_double);
        }

        cur = cur->next = arg;
    }

    *rest = skip(tok, ")");

    Node *node = new_unary(ND_FUNCALL, fn, tok);
    node->func_ty = ty;
    node->ty = ty->return_ty;
    node->args = head.next;
    return node;
}

static Node *postfix(Token **rest, Token *tok) {
    // Compound literal: (type){ initializer-list }
    if (equal(tok, "(") && is_typename(tok->next)) {
        Token *start = tok;
        Type *ty = typename_rule(&tok, tok->next);
        tok = skip(tok, ")");

        if (equal(tok, "{")) {
            if (!current_fn) {
                Obj *var = new_gvar(new_unique_name(), ty);
                var->is_definition = true;
                var->is_static = true;
                gvar_initializer(rest, tok, var);
                return new_var_node(var, start);
            }
            Obj *var = new_lvar("", ty);
            Node *lhs = lvar_initializer(rest, tok, var);
            Node *rhs = new_var_node(var, start);
            return new_binary(ND_COMMA, lhs, rhs, start);
        }
        tok = start;
    }

    Node *node = primary(&tok, tok);

    for (;;) {
        if (equal(tok, "(")) {
            node = funcall(&tok, tok->next, node);
            continue;
        }
        if (equal(tok, "[")) {
            // x[y] is syntactic sugar for *(x + y)
            Token *start = tok;
            Node *idx = expr(&tok, tok->next);
            tok = skip(tok, "]");
            node = new_unary(ND_DEREF, new_add(node, idx, start), start);
            continue;
        }
        if (equal(tok, ".")) {
            node = struct_ref(node, tok->next);
            tok = tok->next->next;
            continue;
        }
        if (equal(tok, "->")) {
            // x->y is syntactic sugar for (*x).y
            node = new_unary(ND_DEREF, node, tok);
            node = struct_ref(node, tok->next);
            tok = tok->next->next;
            continue;
        }
        if (equal(tok, "++")) {
            node = new_inc_dec(node, tok, 1);
            tok = tok->next;
            continue;
        }
        if (equal(tok, "--")) {
            node = new_inc_dec(node, tok, -1);
            tok = tok->next;
            continue;
        }
        *rest = tok;
        return node;
    }
}

static Node *primary(Token **rest, Token *tok) {
    Token *start = tok;

    if (equal(tok, "__extension__"))
        return unary(rest, tok->next);

    // GNU statement expression: ({ stmt1; stmt2; expr; })
    if (equal(tok, "(") && equal(tok->next, "{")) {
        Node *node = new_node(ND_STMT_EXPR, tok);
        node->body = compound_stmt(&tok, tok->next->next)->body;
        *rest = skip(tok, ")");
        return node;
    }

    if (equal(tok, "(")) {
        Node *node = expr(&tok, tok->next);
        *rest = skip(tok, ")");
        return node;
    }

    if (equal(tok, "sizeof")) {
        if (equal(tok->next, "(") && is_typename(tok->next->next)) {
            Type *ty = typename_rule(&tok, tok->next->next);
            *rest = skip(tok, ")");
            return new_ulong(ty->size, start);
        }
        Node *node = unary(rest, tok->next);
        add_type(node);
        return new_ulong(node->ty->size, start);
    }

    if (equal(tok, "__builtin_va_start")) {
        Token *start = tok;
        tok = skip(tok->next, "(");
        Node *ap = assign(&tok, tok);
        tok = skip(tok, ",");
        Node *last = assign(&tok, tok); // Evaluated/validated, not needed at runtime on x86-64
        (void)last;
        *rest = skip(tok, ")");

        Node *node = new_node(ND_VA_START, start);
        node->lhs = ap;
        node->ty = ty_void;
        return node;
    }

    if (equal(tok, "__builtin_va_end")) {
        // No-op on x86-64 System V ABI: evaluate `ap` for side effects and return void
        Token *start = tok;
        tok = skip(tok->next, "(");
        Node *ap = assign(&tok, tok);
        *rest = skip(tok, ")");

        Node *node = new_cast(ap, ty_void);
        node->tok = start;
        return node;
    }

    if (equal(tok, "__builtin_va_copy")) {
        Token *start = tok;
        tok = skip(tok->next, "(");
        Node *dest = assign(&tok, tok);
        tok = skip(tok, ",");
        Node *src = assign(&tok, tok);
        *rest = skip(tok, ")");

        Node *node = new_node(ND_VA_COPY, start);
        node->lhs = dest;
        node->rhs = src;
        node->ty = ty_void;
        return node;
    }

    if (equal(tok, "__builtin_va_arg")) {
        Token *start = tok;
        tok = skip(tok->next, "(");
        Node *ap = assign(&tok, tok);
        tok = skip(tok, ",");
        Type *ty = typename(&tok, tok);
        *rest = skip(tok, ")");

        Node *node = new_node(ND_VA_ARG, start);
        node->lhs = ap;
        node->ty = copy_type(ty);
        return node;
    }

    if (equal(tok, "__builtin_bswap16") ||
        equal(tok, "__builtin_bswap32") ||
        equal(tok, "__builtin_bswap64")) {
        
        Token *start = tok;
        bool is16 = equal(tok, "__builtin_bswap16");
        bool is32 = equal(tok, "__builtin_bswap32");
        tok = skip(tok->next, "(");
        Node *arg = assign(&tok, tok);
        *rest = skip(tok, ")");

        Type *target_ty = is16 ? ty_ushort : (is32 ? ty_uint : ty_ulong);
        Node *node = new_unary(is16 ? ND_BSWAP16 : (is32 ? ND_BSWAP32 : ND_BSWAP64),
                               new_cast(arg, target_ty), start);
        node->ty = target_ty;
        return node;
    }

    if (equal(tok, "__func__") || equal(tok, "__FUNCTION__") || equal(tok, "__PRETTY_FUNCTION__")) {
        const char *name = current_fn ? current_fn->name : "";
        int len = (int)strlen(name) + 1;
        Type *ty = array_of(ty_char, len);
        Obj *var = new_gvar(new_unique_name(), ty);
        var->is_definition = true;
        var->is_static = true;
        var->is_rodata = true;
        var->init_data = malloc(len);
        memcpy(var->init_data, name, len);
        *rest = tok->next;
        return new_var_node(var, tok);
    }


    if (tok->kind == TK_IDENT) {
        VarScope *sc = find_var(tok);
        *rest = tok->next;

        if (sc) {
            if (sc->var)
                return new_var_node(sc->var, tok);
            if (sc->enum_ty)
                return new_num(sc->enum_val, tok);
        }

        // Implicit function declaration fallback (C89 compatibility)
        if (equal(tok->next, "(")) {
            Type *ty = func_type(ty_int);
            Obj *fn = new_gvar(get_ident(tok), ty);
            return new_var_node(fn, tok);
        }

        error_tok(tok, "undefined variable '%.*s'", tok->len, tok->loc);
    }

    if (tok->kind == TK_STR) {
        Type *ty = array_of(ty_char, tok->str_len);
        Obj *var = new_gvar(new_unique_name(), ty);
        var->is_definition = true;
        var->is_static = true;
        var->is_rodata = true;
        var->init_data = malloc(tok->str_len);
        memcpy(var->init_data, tok->str, tok->str_len);
        *rest = tok->next;
        return new_var_node(var, tok);
    }
    if (tok->kind == TK_NUM) {
        Node *node = new_node(ND_NUM, tok);
        if (tok->num_kind >= NUM_FLOAT) {
            node->fval = tok->fval;
            node->ty = (tok->num_kind == NUM_FLOAT) ? ty_float :
                       (tok->num_kind == NUM_DOUBLE) ? ty_double : ty_ldouble;
        } else {
            node->val = (int64_t)tok->ival;
            switch (tok->num_kind) {
            case NUM_INT:    node->ty = ty_int; break;
            case NUM_UINT:   node->ty = ty_uint; break;
            case NUM_LONG:   node->ty = ty_long; break;
            case NUM_ULONG:  node->ty = ty_ulong; break;
            case NUM_LLONG:  node->ty = ty_long; break;
            case NUM_ULLONG: node->ty = ty_ulong; break;
            default:         node->ty = ty_int; break;
            }
        }
        *rest = tok->next;
        return node;
    }

    error_tok(tok, "expected an expression");
    return NULL;
}

static int64_t eval(Node *node) {
    switch (node->kind) {
    case ND_ADD:    return eval(node->lhs) + eval(node->rhs);
    case ND_SUB:    return eval(node->lhs) - eval(node->rhs);
    case ND_MUL:    return eval(node->lhs) * eval(node->rhs);
    case ND_DIV:    return eval(node->lhs) / eval(node->rhs);
    case ND_MOD:    return eval(node->lhs) % eval(node->rhs);
    case ND_NEG:    return -eval(node->lhs);
    case ND_BITAND: return eval(node->lhs) & eval(node->rhs);
    case ND_BITOR:  return eval(node->lhs) | eval(node->rhs);
    case ND_BITXOR: return eval(node->lhs) ^ eval(node->rhs);
    case ND_BITNOT: return ~eval(node->lhs);
    case ND_SHL:    return eval(node->lhs) << eval(node->rhs);
    case ND_SHR:    return eval(node->lhs) >> eval(node->rhs);
    case ND_EQ:     return eval(node->lhs) == eval(node->rhs);
    case ND_NE:     return eval(node->lhs) != eval(node->rhs);
    case ND_LT:     return eval(node->lhs) < eval(node->rhs);
    case ND_LE:     return eval(node->lhs) <= eval(node->rhs);
    case ND_COND:   return eval(node->cond) ? eval(node->then) : eval(node->els);
    case ND_COMMA:  return eval(node->rhs);
    case ND_NOT:    return !eval(node->lhs);
    case ND_LOGAND: return eval(node->lhs) && eval(node->rhs);
    case ND_LOGOR:  return eval(node->lhs) || eval(node->rhs);
    case ND_NUM:    return node->val;
    case ND_CAST: {
        int64_t val = eval(node->lhs);
        if (is_integer(node->ty)) {
            switch (node->ty->size) {
            case 1: return node->ty->is_unsigned ? (int64_t)(uint8_t)(val) : (int64_t)(int8_t)(val);
            case 2: return node->ty->is_unsigned ? (int64_t)(uint16_t)(val) : (int64_t)(int16_t)(val);
            case 4: return node->ty->is_unsigned ? (int64_t)(uint32_t)(val) : (int64_t)(int32_t)(val);
            }
        }
        return val;
    }
    default:
        error_tok(node->tok, "not a compile-time constant expression");
        return 0;
    }
}

static int64_t const_expr(Token **rest, Token *tok) {
    Node *node = conditional(rest, tok);
    return eval(node);
}

static void resolve_goto_labels(void) {
    for (Node *x = gotos; x; x = x->goto_next) {
        for (Node *y = labels; y; y = y->goto_next) {
            if (strcmp(x->label, y->label) == 0) {
                x->unique_label = y->unique_label;
                break;
            }
        }
        if (!x->unique_label)
            error_tok(x->tok, "use of undeclared label '%s'", x->label);
    }
    gotos = labels = NULL;
}

static void create_param_lvars(Type *param) {
    if (param) {
        create_param_lvars(param->next);
        if (!param->name)
            error_tok(param->name_pos, "parameter name omitted");
        new_lvar(get_ident(param->name), param);
    }
}

static Token *function_def(Token *tok, Type *basety, VarAttr *attr) {
    Type *ty = declarator(&tok, tok, basety, attr);
    if (!ty->name)
        error_tok(tok, "function name omitted");

    Obj *fn = new_gvar(get_ident(ty->name), ty);
    fn->is_function = true;
    fn->is_definition = !consume(&tok, tok, ";");
    fn->is_static = attr->is_static;

    if (!fn->is_definition)
        return tok;

    current_fn = fn;
    locals = NULL;
    enter_scope();
    create_param_lvars(ty->params);
    fn->params = locals;

    if (ty->is_variadic) {
        fn->va_area = new_lvar("__va_area__", array_of(ty_char, 176));
    }

    if (attr->asm_name) {
        fn->asm_name = attr->asm_name;
    }

    tok = skip(tok, "{");
    fn->body = compound_stmt(&tok, tok);
    fn->locals = locals;
    leave_scope();
    resolve_goto_labels();
    return tok;
}

static int64_t eval2(Node *node, char **label);

// Evaluate a constant expression and optionally capture a base global symbol (`*label`)
static int64_t eval_rval(Node *node, char **label) {
    switch (node->kind) {
    case ND_VAR:
        if (node->var->is_local)
            error_tok(node->tok, "not a compile-time constant");
        *label = node->var->name;
        return 0;
    case ND_DEREF:
        return eval2(node->lhs, label);
    case ND_MEMBER:
        return eval_rval(node->lhs, label) + node->member->offset;
    default:
        error_tok(node->tok, "invalid global initializer");
        return 0;
    }
}

static int64_t eval2(Node *node, char **label) {
    switch (node->kind) {
    case ND_ADD:    return eval2(node->lhs, label) + eval(node->rhs);
    case ND_SUB:    return eval2(node->lhs, label) - eval(node->rhs);
    case ND_MUL:    return eval(node->lhs) * eval(node->rhs);
    case ND_DIV:    return eval(node->lhs) / eval(node->rhs);
    case ND_MOD:    return eval(node->lhs) % eval(node->rhs);
    case ND_NEG:    return -eval(node->lhs);
    case ND_BITAND: return eval(node->lhs) & eval(node->rhs);
    case ND_BITOR:  return eval(node->lhs) | eval(node->rhs);
    case ND_BITXOR: return eval(node->lhs) ^ eval(node->rhs);
    case ND_BITNOT: return ~eval(node->lhs);
    case ND_SHL:    return eval(node->lhs) << eval(node->rhs);
    case ND_SHR:    return eval(node->lhs) >> eval(node->rhs);
    case ND_EQ:     return eval(node->lhs) == eval(node->rhs);
    case ND_NE:     return eval(node->lhs) != eval(node->rhs);
    case ND_LT:     return eval(node->lhs) < eval(node->rhs);
    case ND_LE:     return eval(node->lhs) <= eval(node->rhs);
    case ND_COND:   return eval(node->cond) ? eval2(node->then, label) : eval2(node->els, label);
    case ND_COMMA:  return eval2(node->rhs, label);
    case ND_NOT:    return !eval(node->lhs);
    case ND_LOGAND: return eval(node->lhs) && eval(node->rhs);
    case ND_LOGOR:  return eval(node->lhs) || eval(node->rhs);
    case ND_CAST: {
        int64_t val = eval2(node->lhs, label);
        if (is_integer(node->ty)) {
            switch (node->ty->size) {
            case 1: return node->ty->is_unsigned ? (int64_t)(uint8_t)val  : (int64_t)(int8_t)val;
            case 2: return node->ty->is_unsigned ? (int64_t)(uint16_t)val : (int64_t)(int16_t)val;
            case 4: return node->ty->is_unsigned ? (int64_t)(uint32_t)val : (int64_t)(int32_t)val;
            }
        }
        return val;
    }
    case ND_ADDR:
        return eval_rval(node->lhs, label);
    case ND_VAR:
        if (!node->var->is_local &&
            (node->var->ty->kind == TY_ARRAY || node->var->ty->kind == TY_FUNC)) {
            *label = node->var->name;
            return 0;
        }
        error_tok(node->tok, "not a compile-time constant");
        return 0;
    case ND_NUM:
        return node->val;
    default:
        error_tok(node->tok, "not a compile-time constant");
        return 0;
    }
}

static void write_buf(char *buf, uint64_t val, int sz) {
    if (sz == 1)      *(uint8_t *)buf = (uint8_t)val;
    else if (sz == 2) *(uint16_t *)buf = (uint16_t)val;
    else if (sz == 4) *(uint32_t *)buf = (uint32_t)val;
    else if (sz == 8) *(uint64_t *)buf = val;
}

static Relocation *write_gvar_data(Relocation *cur, Initializer *init, Type *ty,
                                   char *buf, int offset) {
    if (ty->kind == TY_ARRAY) {
        int sz = ty->base->size;
        for (int i = 0; i < ty->array_len; i++)
            cur = write_gvar_data(cur, init->children[i], ty->base, buf, offset + sz * i);
        return cur;
    }

    if (ty->kind == TY_STRUCT) {
        int idx = 0;
        for (Member *mem = ty->members; mem; mem = mem->next) {
            Initializer *child = init->children[idx++];
            if (mem->is_bitfield) {
                if (mem->bit_width == 0 || !child->expr)
                    continue;
                uint64_t val = (uint64_t)eval(child->expr);
                uint64_t mask = (mem->bit_width == 64) ? ~0ULL : ((1ULL << mem->bit_width) - 1);
                val = (val & mask) << mem->bit_offset;

                // Read existing bytes in storage unit, OR in new bitfield, and write back
                uint64_t cur_val = 0;
                memcpy(&cur_val, buf + offset + mem->offset, mem->ty->size);
                cur_val |= val;
                memcpy(buf + offset + mem->offset, &cur_val, mem->ty->size);
            } else {
                cur = write_gvar_data(cur, child, mem->ty, buf, offset + mem->offset);
            }
        }
        return cur;
    }

    if (ty->kind == TY_UNION) {
        for (Member *mem = ty->members; mem; mem = mem->next) {
            if (has_init_value(init->children[mem->idx]))
                return write_gvar_data(cur, init->children[mem->idx], mem->ty, buf, offset);
        }
        return cur;
    }

    if (!init->expr)
        return cur;

    if (ty->kind == TY_FLOAT) {
        *(float *)(buf + offset) = (float)init->expr->fval;
        return cur;
    }
    if (ty->kind == TY_DOUBLE) {
        *(double *)(buf + offset) = (double)init->expr->fval;
        return cur;
    }

    char *label = NULL;
    uint64_t val = (uint64_t)eval2(init->expr, &label);

    if (!label) {
        write_buf(buf + offset, val, ty->size);
        return cur;
    }

    Relocation *rel = calloc(1, sizeof(Relocation));
    rel->offset = offset;
    rel->label = label;
    rel->addend = (long)val;
    cur->next = rel;
    return rel;
}

static void gvar_initializer(Token **rest, Token *tok, Obj *var) {
    Initializer *init = initializer(rest, tok, var->ty, &var->ty);
    Relocation head = {0};
    char *buf = calloc(1, var->ty->size);
    write_gvar_data(&head, init, var->ty, buf, 0);
    var->init_data = buf;
    var->rel = head.next;
}

static Token *global_variable(Token *tok, Type *basety, VarAttr *attr) {
    bool first = true;
    while (!consume(&tok, tok, ";")) {
        if (!first)
            tok = skip(tok, ",");
        first = false;

        VarAttr decl_attr = *attr;
        Type *ty = declarator(&tok, tok, basety, &decl_attr);
        if (is_attribute_kw(tok))
            parse_attribute_list(&tok, tok, &decl_attr);
        if (!ty->name)
            error_tok(tok, "variable name omitted");

        Obj *var = new_gvar(get_ident(ty->name), ty);
        if (decl_attr.align > var->align)
            var->align = decl_attr.align;
        var->is_definition = !attr->is_extern;
        var->is_static = attr->is_static;
        if (decl_attr.asm_name)
            var->asm_name = decl_attr.asm_name;
        else if (attr->asm_name)
            var->asm_name = attr->asm_name;

        if (equal(tok, "="))
            gvar_initializer(&tok, tok->next, var);
    }
    return tok;
}

static bool is_function_lookahead(Token *tok) {
    if (equal(tok, ";"))
        return false;
    Type dummy = {0};
    Type *ty = declarator(&tok, tok, &dummy, NULL);
    return ty->kind == TY_FUNC;
}

Obj *parse(Token *tok) {
    init_builtin_types();

    globals = NULL;

    while (tok->kind != TK_EOF) {
        VarAttr attr = {0};
        Type *basety = declspec(&tok, tok, &attr);

        // typedef
        if (attr.is_typedef) {
            parse_typedef(&tok, tok, basety);
            continue;
        }

        // Standalone struct/union/enum declaration: `struct Foo { int x; };`
        if (equal(tok, ";")) {
            tok = tok->next;
            continue;
        }

        // Function prototype or definition
        if (is_function_lookahead(tok)) {
            tok = function_def(tok, basety, &attr);
            continue;
        }

        // Global variable declaration
        tok = global_variable(tok, basety, &attr);
    }

    return globals;
}

void print_type(Type *ty) {
    if (!ty) { printf("void"); return; }
    switch (ty->kind) {
    case TY_VOID:   printf("void"); break;
    case TY_BOOL:   printf("_Bool"); break;
    case TY_CHAR:   printf("%schar", ty->is_unsigned ? "unsigned " : ""); break;
    case TY_SHORT:  printf("%sshort", ty->is_unsigned ? "unsigned " : ""); break;
    case TY_INT:    printf("%sint", ty->is_unsigned ? "unsigned " : ""); break;
    case TY_LONG:   printf("%slong", ty->is_unsigned ? "unsigned " : ""); break;
    case TY_FLOAT:  printf("float"); break;
    case TY_DOUBLE: printf("double"); break;
    case TY_PTR:    print_type(ty->base); printf("*"); break;
    case TY_ARRAY:  print_type(ty->base); printf("[%d]", ty->array_len); break;
    case TY_STRUCT: printf("struct(%dB)", ty->size); break;
    case TY_UNION:  printf("union(%dB)", ty->size); break;
    case TY_FUNC:   print_type(ty->return_ty); printf("()"); break;
    default:        printf("type(%d)", ty->kind); break;
    }
}

void print_ast(Node *node, int indent) {
    if (!node) return;
    for (int i = 0; i < indent; i++) printf("  ");

    switch (node->kind) {
    case ND_BLOCK:
        printf("BLOCK\n");
        for (Node *n = node->body; n; n = n->next) print_ast(n, indent + 1);
        break;
    case ND_RETURN:
        printf("RETURN\n");
        print_ast(node->lhs, indent + 1);
        break;
    case ND_IF:
        printf("IF\n");
        print_ast(node->cond, indent + 1);
        print_ast(node->then, indent + 1);
        if (node->els) print_ast(node->els, indent + 1);
        break;
    case ND_FOR:
        printf("FOR/WHILE\n");
        print_ast(node->init, indent + 1);
        print_ast(node->cond, indent + 1);
        print_ast(node->inc, indent + 1);
        print_ast(node->then, indent + 1);
        break;
    case ND_ASSIGN:
        printf("ASSIGN : "); print_type(node->ty); printf("\n");
        print_ast(node->lhs, indent + 1);
        print_ast(node->rhs, indent + 1);
        break;
    case ND_ADD: case ND_SUB: case ND_MUL: case ND_DIV:
    case ND_EQ:  case ND_NE:  case ND_LT:  case ND_LE:
        printf("BINOP(%.*s) : ", node->tok->len, node->tok->loc);
        print_type(node->ty); printf("\n");
        print_ast(node->lhs, indent + 1);
        print_ast(node->rhs, indent + 1);
        break;
    case ND_VAR:
        printf("VAR(%s) : ", node->var->name); print_type(node->ty); printf("\n");
        break;
    case ND_NUM:
        printf("NUM(%lld) : ", (long long)node->val); print_type(node->ty); printf("\n");
        break;
    case ND_EXPR_STMT:
        printf("EXPR_STMT\n");
        print_ast(node->lhs, indent + 1);
        break;
    case ND_FUNCALL:
        printf("FUNCALL : "); print_type(node->ty); printf("\n");
        print_ast(node->lhs, indent + 1);
        for (Node *a = node->args; a; a = a->next) print_ast(a, indent + 1);
        break;
    default:
        printf("NODE(kind=%d)\n", node->kind);
        break;
    }
}

