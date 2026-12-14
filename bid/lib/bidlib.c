/* The bidder (`BidLib.lean`) with a C interface: C strings in, C strings out.

   bid_init()                 starts the Lean runtime; 0 when it started
   bid_open(dir, prelude)     a system's handle as text, or "error: …"
   bid_bid(handle, line)      the answer to one case, as `bidc bid` gives it
   bid_free(text)             frees a string the two above return */

#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

lean_object *initialize_bid_BidLib(uint8_t builtin);
void lean_initialize_runtime_module(void);
void lean_init_task_manager(void);
void lean_io_mark_end_initialization(void);
lean_object *bid_lib_open(lean_object *dir, lean_object *prelude);
lean_object *bid_lib_bid(uint32_t handle, lean_object *line);

int bid_init(void) {
    lean_initialize_runtime_module();
    lean_object *res = initialize_bid_BidLib(1);
    lean_io_mark_end_initialization();
    if (!lean_io_result_is_ok(res)) {
        lean_io_result_show_error(res);
        lean_dec_ref(res);
        return 1;
    }
    lean_dec_ref(res);
    lean_init_task_manager();
    return 0;
}

/* The string an IO action returned, copied out; its error's text if it failed. */
static char *text_of(lean_object *res) {
    if (!lean_io_result_is_ok(res)) {
        lean_dec_ref(res);
        return strdup("error: the bidder failed");
    }
    lean_object *s = lean_io_result_get_value(res);
    char *out = strdup(lean_string_cstr(s));
    lean_dec_ref(res);
    return out;
}

char *bid_open(const char *dir, const char *prelude) {
    return text_of(bid_lib_open(lean_mk_string(dir), lean_mk_string(prelude)));
}

char *bid_bid(uint32_t handle, const char *line) {
    return text_of(bid_lib_bid(handle, lean_mk_string(line)));
}

void bid_free(char *text) { free(text); }
