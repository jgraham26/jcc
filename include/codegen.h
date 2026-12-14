#pragma once

#include <stdio.h>
#include "ir.h"
#include "parser.h"

void codegen_x86(Obj *globals, IRFunc *ir_list, FILE *output, const OptConfig *opt);