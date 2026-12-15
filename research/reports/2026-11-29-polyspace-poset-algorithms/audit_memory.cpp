// Single-process, single-input probe. No oracle, caches or fixture generator.
// Compile with -finstrument-functions -finstrument-functions-exclude-file-list=/usr/
#include "audit_counter.hpp"
#include <cstdio>
#include <cstdlib>
#include <sys/resource.h>

using namespace audit;
namespace {
std::uintptr_t lowest = UINTPTR_MAX;
std::size_t live = 0, peak = 0;
void* allocate(std::size_t n) {
    peak = std::max(peak, live += n);
    return std::malloc(n);
}
void* resize(void* p, std::size_t old, std::size_t n) {
    live -= old;
    peak = std::max(peak, live += n);
    return std::realloc(p,n);
}
void release(void* p, std::size_t n) {
    live -= n;
    std::free(p);
}
} // namespace

// Sample a stack address at each application function entry (Linux x86-64).
extern "C" __attribute__((no_instrument_function))
void __cyg_profile_func_enter(void*, void*) {
    char marker;
    auto here = reinterpret_cast<std::uintptr_t>(&marker);
    if (here < lowest) lowest = here;
}
extern "C" __attribute__((no_instrument_function))
void __cyg_profile_func_exit(void*, void*) {}

int main(int argc, char** argv) {
    assert(argc == 2);
    mp_set_memory_functions(allocate,resize,release);
    constexpr int n = limit;
    Order p;
    auto arc = [&](int i, int j) { p.pred[j] |= 1u << i; p.succ[i] |= 1u << j; };
    char which = argv[1][0];
    Count expected = 0;
    if (which == 'U') { // least element, then an antichain
        for (int j = 1; j < n; ++j) arc(0,j);
        expected = fact[n-1];
    } else if (which == 'A') { // long enough halves for nested vector calls
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) arc(i,j);
        expected = 1;
    } else {
        int m = which == 'B' ? 9 : 6;
        for (int i = 0; i < 2*m; i += 2) arc(i,i+1);
        expected = fact[n] >> m;
        if (which == 'C') {
            arc(0,3); // one four-vertex fence has five orders instead of six
            expected = expected/6*5;
        }
    }
    char marker;
    auto start = reinterpret_cast<std::uintptr_t>(&marker);
    lowest = start;
    Plan plan(p,n);
    Branch b = plan.select(n);
    Count result = evaluate(p,n,plan,b);
    auto stack = start-lowest;
    assert(which == "UABC"[b] && result == expected && !live && stack);
    rusage usage{};
    getrusage(RUSAGE_SELF,&usage);
    std::printf("%c %d %lu %zu %zu %ld\n",which,n,result,stack,peak,usage.ru_maxrss);
}
