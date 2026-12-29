// Input from seeds94.py or seeds95.py. Restore all lists at equality as in replay74,
// retaining a root of minimum adjusted score. Output adjacency masks.
#define RESTORE_ONLY
#include "replay74.cpp"
#include "number94.hpp"
#include <map>
#include <set>

struct Branch {
    int n, e, k, a, q, c;
    std::uint64_t lists = 0, low = 0;
    std::set<Graph> images;

    void process(const Graph& core) {
        int d = n-1-q, score = 2*c+2*d*d-a*d;
        assert(int(core.size()) == q && n<=25 && score*n <= 2*e*(n-a));
        int m = 0;
        for (int i=0; i<q; ++i) {
            assert(core[i] < (1u << q) && !(core[i] >> i & 1));
            m += size(core[i]);
            for (int j=0; j<i; ++j) {
                assert((core[i] >> j & 1) == (core[j] >> i & 1));
                if (core[i] >> j & 1) assert(!(core[i] & core[j]));
            }
        }
        assert(m == 2*c);
        Graph g(n);
        Extensions search(core, k, d, e-c-d, [&](const Mask* rows) {
            ++lists;
            std::copy(core.begin(), core.end(), g.begin());
            g.back() = ((1u << d)-1) << q;
            for (int j=0; j<d; ++j) {
                g[q+j] = rows[j] | (1u << (n-1));
                for (Mask r=rows[j]; r; r &= r-1) g[first(r)] |= 1u << (q+j);
            }
            for (Mask hood : g) {
                int degree = size(hood), left = e;
                for (Mask r=hood; r; r &= r-1) left -= size(g[first(r)]);
                if (2*left+2*degree*degree-a*degree < score) return;
            }
            Number label{g, {}};
            label.visit({}, 1);
            ++low;
            images.insert(std::move(label.best));
        });
    }
};

int main() {
    std::map<std::pair<int,int>,std::vector<Graph>> known;
    int n, e, k, a, parts;
    while (std::cin >> n >> e >> k >> a >> parts) {
        std::set<Graph> all;
        while (parts--) {
            int q, c, count;
            std::cin >> q >> c >> count;
            assert(std::cin && count != 0);
            // A completed cover can be empty, for instance at 17/24.
            assert((count == -1) == (known.count({q,c}) != 0));
            auto& cores = known[{q,c}];
            if (count != -1) {
                assert(count > 0);
                cores.resize(count, Graph(q));
                for (Graph& g : cores)
                    for (Mask& x : g) std::cin >> x;
                assert(std::cin);
            }
            Branch part{n,e,k,a,q,c,0,0,{}};
            #pragma omp parallel
            {
                Branch local{n,e,k,a,q,c,0,0,{}};
                #pragma omp for schedule(dynamic)
                for (unsigned i=0; i<cores.size(); ++i) local.process(cores[i]);
                #pragma omp critical
                {
                    part.lists += local.lists;
                    part.low += local.low;
                    part.images.merge(local.images);
                }
            }
            std::cerr << n << ' ' << q << ' ' << c << ' ' << cores.size() << ' '
                      << part.lists << ' ' << part.low << ' ' << part.images.size() << std::endl;
            all.merge(part.images);
        }
        std::cerr << n << " total " << all.size() << std::endl;
        if (n == 25) {
            for (const auto& g : all) {
                for (Mask x : g) std::cout << x << ' ';
                std::cout << '\n';
            }
        } else known[{n,e}].assign(all.begin(),all.end());
    }
    assert(std::cin.eof());
}
