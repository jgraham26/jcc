#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
#include <string.h>

#include "ir.h"
#include "lexer.h"
#include "parser.h"
#include "codegen.h"

char* read_file(const char* path) {
    FILE* fp = fopen(path, "rb");
    if (!fp) {
        perror(path);
        exit(1);
    }

    fseek(fp, 0, SEEK_END);
    long size = ftell(fp);
    rewind(fp);

    char* buf = malloc(size + 2);
    if (fread(buf, 1, size, fp) != (size_t)size) {
        perror("fread");
        exit(1);
    }
    if (size == 0 || buf[size - 1] != '\n') buf[size++] = '\n';
    buf[size] = '\0';
    fclose(fp);
    return buf;
}

void print_usage(const char* prog_name) {
    fprintf(stderr, "Usage: %s <in.c> <out.s> [-l]\n", prog_name);
    exit(1);
}

typedef struct {
    const char* in_file;
    const char* out_file;
    bool dump_lex;
    bool dump_parser;
    bool dump_ir;
} args_t;


void dump_args(args_t* args) {
    printf("in file: %s\n", args->in_file);
    printf("out file: %s\n", args->out_file);
    printf("dump lex: %s\n", (args->dump_lex ? "true" : "false"));
    printf("dump parser: %s\n", (args->dump_parser ? "true" : "false"));
}


int main(int argc, char* argv[]) {
    if (argc < 3) {
        print_usage(argv[0]);
    }

    args_t args = {0};

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-l") == 0) {
            args.dump_lex = true;
        } else if (strcmp(argv[i], "-p") == 0) {
            args.dump_parser = true;
        } else if (strcmp(argv[i], "-i") == 0) {
            args.dump_ir = true; 
        } else if (!args.in_file) {
            args.in_file = argv[i];
        } else if (!args.out_file) {
            args.out_file = argv[i];
        } else {
            print_usage(argv[0]);
        }
    }

    if (!args.in_file || !args.out_file) {
        print_usage(argv[0]);
    }


    char* src = read_file(args.in_file);

    Token* tok = lex_string(args.in_file, src);
    
    if (args.dump_lex) {
        dump_lexer(tok);
        return 0;
    }

    Obj* prog = parse(tok);

    if (args.dump_parser) {
        for (Obj *fn = prog; fn; fn = fn->next) {
            if (!fn->is_function || !fn->is_definition) continue;
            printf("Function: %s -> ", fn->name);
            print_type(fn->ty->return_ty);
            printf("\n");
            print_ast(fn->body, 1);
        }
        return 0;
    }

    IRFunc* ir = ast_to_tac(prog);

    if (args.dump_ir) {
        printf("before optimization: \n");
        dump_tac(ir);
        printf("after optimization: \n");
        optimize_tac(ir);
        dump_tac(ir);
        return 0;
    }

    optimize_tac(ir);

    FILE* out = fopen(args.out_file, "w");
    if (!out) {
        perror(args.out_file);
        return 1;
    }
    codegen_x86(prog, ir, out);
    fclose(out);

    return 0;
}