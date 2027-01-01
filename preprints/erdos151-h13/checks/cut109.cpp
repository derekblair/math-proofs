// Restore minima at 27/84, or every root in the selected windows at 27/85.
// Count independent quadruples by the number of remaining blanks.
#define RESTORE_ONLY
#include "replay74.cpp"
#include <omp.h>
#include <string>

namespace {
struct Counts {
    long long lists = 0, roots = 0, marks = 0, few[3]{};
    void add(const Counts& other) {
        lists += other.lists;
        roots += other.roots;
        marks += other.marks;
        for (int i=0; i<3; ++i) few[i] += other.few[i];
    }
};

void placements(const Graph& g, Counts& counts, int left=4,
                Mask pool=(1u<<27)-1, Mask covered=0) {
    while (size(pool)>=left) {
        int v = first(pool);
        pool &= pool-1;
        Mask hit = covered | g[v];
        if (left>1) {
            placements(g,counts,left-1,pool & ~g[v],hit);
        } else {
            ++counts.marks;
            int blanks = 23-size(hit);
            assert(blanks>=0);
            if (blanks<=2) ++counts.few[blanks];
        }
    }
}

void restore(const Graph& core, int c, Counts& counts, int edges, bool exact) {
    int q = core.size(), d = 26-q, score = 2*c+2*d*d-12*d;
    assert((edges==85 || score<94) && 5<=d && d<=7);
    int mass = 0;
    for (int i=0; i<q; ++i) {
        assert(core[i]<(1u<<q) && !(core[i]>>i&1));
        mass += size(core[i]);
        for (int j=0; j<i; ++j) {
            assert((core[i]>>j&1)==(core[j]>>i&1));
            if (core[i]>>j&1) assert(!(core[i]&core[j]));
        }
    }
    assert(mass==2*c);
    // Extending all rows independently to maximal sets can only
    // shrink their common missed sets. Repeated rows are allowed.
    if (!exact) {
        bool possible = false;
        Extensions enlarged(core,6,d,-1,[&](const Mask*) { possible = true; });
        if (!possible) return;
    }
    Graph g(27);
    Extensions search(core,6,d,edges-c-d,[&](const Mask* rows) {
        ++counts.lists;
        std::copy(core.begin(),core.end(),g.begin());
        g[26] = ((1u<<d)-1)<<q;
        for (int j=0; j<d; ++j) {
            g[q+j] = rows[j] | (1u<<26);
            for (Mask r=rows[j]; r; r &= r-1) g[first(r)] |= 1u<<(q+j);
        }
        if (edges==84) for (Mask row : g) {
            int deg = size(row), left = 84;
            for (Mask r=row; r; r &= r-1) left -= size(g[first(r)]);
            if (2*left+2*deg*deg-12*deg<score) return;
        }
        ++counts.roots;
        placements(g,counts);
    });
}
}

int main(int argc, char** argv) {
    bool exact = argc==2 && std::string(argv[1])=="--exact";
    bool extra = argc==2 && std::string(argv[1])=="--85";
    assert(argc==1 || exact || extra);
    int edges = extra ? 85 : 84;
    const int branches[][3] = {{19,37,11},{19,38,417},{19,39,10447},
        {20,44,15},{20,45,479},{20,46,10119},{21,51,4},{21,52,70}};
    std::cout << "order edges cores lists " << (edges==84 ? "minima" : "roots")
              << " quadruples blank0 blank1 blank2\n";
    for (const auto& wanted : branches) {
        if (edges==84 && wanted[0]==21 && wanted[1]==52) break;
        int q,c,n;
        std::cin >> q >> c >> n;
        assert(std::cin && q==wanted[0] && c==wanted[1] && n==wanted[2]);
        std::vector<Graph> cores(n,Graph(q));
        for (auto& g : cores) for (Mask& x : g) std::cin >> x;
        assert(std::cin);
        Counts counts;
        #pragma omp parallel
        {
            Counts part;
            #pragma omp for schedule(dynamic)
            for (int i=0; i<n; ++i) restore(cores[i],c,part,edges,exact);
            #pragma omp critical
            counts.add(part);
        }
        std::cout << q << ' ' << c << ' ' << n << ' ' << counts.lists << ' '
                  << counts.roots << ' ' << counts.marks;
        for (auto x : counts.few) std::cout << ' ' << x;
        std::cout << std::endl;
    }
    std::cin >> std::ws;
    return std::cin.eof() && std::cout ? 0 : 1;
}
