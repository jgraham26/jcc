#include <stdbool.h>
#include <string.h>
#include "opt.h"

void opt_init_level(OptConfig *cfg, int level) {
    memset(cfg, 0, sizeof(*cfg));
    cfg->opt_level = level;
    
    if (level >= 1) {
        cfg->fold_constants = true;
        cfg->copy_propagation = true;
        cfg->dce = true;
        cfg->direct_memory = true;
    }
    if (level >= 2) {
        cfg->forward_stores = true;
        cfg->cse = true;
        cfg->elim_memzero = true;
        cfg->reg_alloc = true;
    }
}

bool opt_parse_flag(OptConfig* cfg, const char* arg) {
    if (strncmp(arg, "-f", 2) != 0) {
        return false;
    }

    const char* name = arg + 2;
    bool enable = true;
    if (strncmp(name, "no-", 3) == 0) {
        enable = false;
        name += 3;
    }

    if (strcmp(name, "fold-constants") == 0)   { cfg->fold_constants   = enable; return true; }
    if (strcmp(name, "copy-propagation") == 0) { cfg->copy_propagation = enable; return true; }
    if (strcmp(name, "forward-stores") == 0)   { cfg->forward_stores   = enable; return true; }
    if (strcmp(name, "cse") == 0)              { cfg->cse              = enable; return true; }
    if (strcmp(name, "elim-memzero") == 0)     { cfg->elim_memzero     = enable; return true; }
    if (strcmp(name, "dce") == 0)              { cfg->dce              = enable; return true; }
    if (strcmp(name, "direct-memory") == 0)    { cfg->direct_memory    = enable; return true; }
    if (strcmp(name, "regalloc") == 0)         { cfg->reg_alloc        = enable; return true; }

    return false;
}