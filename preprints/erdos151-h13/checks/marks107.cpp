// Literal extension lists at 24/58. Count every minimum root, without
// identifying isomorphic images. Use the subset test in replay74.
#define RESTORE_ONLY
#include "replay74.cpp"

struct Branch107 {
    int q, c;
    long long lists = 0, roots = 0, quadruples = 0;
    long long counts[3]{};

    template<int k>
    void marks(const Graph& g, Mask pool, Mask used, Mask labels) {
        while (pool) {
            Mask x = pool & -pool;
            pool ^= x;
            Mask row = g[first(x)];
            if constexpr (k == 1) {
                ++quadruples;
                int t = 20 - size(used | row);
                assert(t >= 0);
                if (t > 2) continue;
                ++counts[t];
                for (Mask v : g) std::cout << v << ' ';
                std::cout << (labels | x) << '\n';
            } else {
                marks<k-1>(g, pool & ~row, used | row, labels | x);
            }
        }
    }

    void run(const Graph& core) {
        int d = 23-q, score = 2*c + 2*d*d - 5*d;
        assert(24*score <= 19*116);
        int total = 0;
        for (int i=0; i<q; ++i) {
            assert(core[i] < (1u<<q) && !(core[i]>>i&1));
            total += size(core[i]);
            for (int j=0; j<i; ++j) {
                assert((core[i]>>j&1) == (core[j]>>i&1));
                if (core[i]>>j&1) assert(!(core[i] & core[j]));
            }
        }
        assert(total == 2*c);
        Graph g(24);
        Extensions check(core, 6, d, 58-c-d, [&](const Mask* rows) {
            ++lists;
            std::copy(core.begin(), core.end(), g.begin());
            g.back() = ((1u<<d)-1)<<q;
            for (int j=0; j<d; ++j) {
                g[q+j] = rows[j] | (1u<<23);
                for (Mask r=rows[j]; r; r&=r-1) g[first(r)] |= 1u<<(q+j);
            }
            for (Mask row : g) {
                int degree = size(row), left = 58;
                for (Mask r=row; r; r&=r-1) left -= size(g[first(r)]);
                if (2*left + 2*degree*degree - 5*degree < score) return;
            }
            ++roots;
            marks<4>(g, (1u<<24)-1, 0, 0);
        });
    }
};

int main() {
    int q, c, n;
    std::ios::sync_with_stdio(false);
    while (std::cin >> q >> c >> n) {
        assert(q >= 18 && q <= 20 && n > 0);
        Branch107 part{q,c};
        Graph core(q);
        for (int i=0; i<n; ++i) {
            for (Mask& x : core) std::cin >> x;
            assert(std::cin);
            part.run(core);
        }
        std::cerr << q << ' ' << c << ' ' << n << ' ' << part.lists << ' '
                  << part.roots << ' ' << part.quadruples;
        for (auto x : part.counts) std::cerr << ' ' << x;
        std::cerr << std::endl;
    }
    std::cout.flush();
    return std::cin.eof() && std::cout ? 0 : 1;
}
