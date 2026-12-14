#pragma once

#include <stdbool.h>

typedef struct {
    int opt_level;

    bool fold_constants;
    bool copy_propagation;
    bool forward_stores;
    bool cse;
    bool elim_memzero;
    bool dce;

    bool direct_memory;
    bool reg_alloc;
} OptConfig;

void opt_init_level(OptConfig *cfg, int level);
bool opt_parse_flag(OptConfig *cfg, const char *flag);