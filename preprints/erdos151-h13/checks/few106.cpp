// Order-25 restorations. Direct enumeration of all independent quadruples.
// Emit the graph and four marks whenever they miss at most two vertices.
#ifdef NDEBUG
#error Assertions required
#endif
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <iostream>
#include <string>

using Mask = unsigned;
constexpr Mask full = (1u<<25)-1;
using Graph = std::array<Mask,25>;

struct Census {
    long long all = 0;
    std::array<long long,3> raw{};

    void examine(const Graph& g, Mask marks, Mask hits) {
        ++all;
        int blanks = 21-std::popcount(hits);
        if (blanks>2) return;
        for (Mask row : g) std::cout << row << " ";
        std::cout << marks << "\n";
        assert(blanks>=0);
        ++raw[blanks];
    }

    template<int k> void search(const Graph& g, Mask pool, Mask marks, Mask hits) {
        while (pool) {
            Mask bit=pool&-pool;
            pool^=bit;
            Mask row=g[std::countr_zero(bit)];
            if constexpr (k==1) examine(g,marks|bit,hits|row);
            else search<k-1>(g,pool&~row,marks|bit,hits|row);
        }
    }
};

int main(int argc, char** argv) {
    assert(argc==2);
    int e=std::stoi(argv[1]), count=0;
    assert(e==66 || e==67);
    std::ios::sync_with_stdio(false);
    Census c;
    for (std::string line; std::getline(std::cin,line); ) {
        const char* p=line.data();
        const char* end=p+line.size();
        Graph g{};
        int degree=0;
        for (int i=0; i<25; ++i) {
            auto read=std::from_chars(p,end,g[i]);
            assert(read.ec==std::errc());
            p=read.ptr;
            while (p<end && *p==' ') ++p;
            assert(g[i]<=full && !(g[i]>>i&1));
            degree+=std::popcount(g[i]);
            for (int j=0; j<i; ++j) {
                assert((g[i]>>j&1)==(g[j]>>i&1));
                if (g[i]>>j&1) assert(!(g[i]&g[j]));
            }
        }
        assert(p==end && degree==2*e);
        c.search<4>(g,full,0,0);
        ++count;
    }
    assert(std::cin.eof());
    std::cout << count << ' ' << c.all;
    for (auto n : c.raw) std::cout << ' ' << n;
    std::cout << '\n';
}
