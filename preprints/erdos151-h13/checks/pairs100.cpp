// Split the unbudgeted 25/67 check at rows meeting every seven.
// For a designated such row add the sixes it misses as pair tests.
// Emit every table needing another argument and every reserved row.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = unsigned;
using Graph = std::array<Mask,25>;
using Word = std::uint64_t;
using Pool = std::array<Word,16>;
constexpr Mask full = (1u<<25)-1;
int first(Word w) { return __builtin_ctzll(w); }
int size(Mask m) { return __builtin_popcount(m); }

struct Record {
    int rows = 0, sevens = 0;
    std::vector<Mask> reserved, pending;
    bool eight = false;
};

struct Test {
    const Graph& g;
    Mask row[1024];
    int n = 0, words = 0;
    Pool at[25]{}, all{}, adj[1024]{};

    // Pivot on a vertex not yet dominated, including the excluded set.
    // Every maximal extension contains that vertex or one of its neighbors.
    void maximal(Mask chosen, Mask avail, Mask excluded) {
        if (!avail) {
            if (!excluded) {
                assert(n < 1024 && size(chosen)<=7);
                row[n++] = chosen;
            }
            return;
        }
        int v = first(avail | excluded);
        for (Mask m = avail & (g[v] | (1u<<v)); m; m &= m-1) {
            int x = first(m);
            Mask b = 1u<<x;
            avail ^= b;
            maximal(chosen | b, avail & ~g[x], excluded & ~g[x]);
            excluded |= b;
        }
    }

    // Delete all pairs missing the same test, including the diagonal.
    void forbid(Mask s) {
        Pool missed = all;
        for (; s; s &= s-1) {
            int v = first(s);
            for (int j=0; j<words; ++j) missed[j] &= ~at[v][j];
        }
        for (int w=0; w<words; ++w)
            for (Word bits=missed[w]; bits; bits &= bits-1) {
                int i = w*64+first(bits);
                for (int j=0; j<words; ++j) adj[i][j] &= ~missed[j];
            }
    }

    void sixes(Mask s, Mask avail, int need) {
        if (!need) { forbid(s); return; }
        while (size(avail)>=need) {
            int i = first(avail);
            avail &= avail-1;
            sixes(s | (1u<<i), avail & ~g[i], need-1);
        }
    }

    bool emptyTag(int i) const { return (adj[i][i/64] >> (i%64)) & 1; }

    // Pool has no loops. Cover a subset with need-1 independent
    // classes. Try the first uncovered member of a hypothetical clique.
    bool pack(Pool pool, int need) const {
        Pool branch = pool;
        for (int k=1; k<need; ++k) {
            Pool left = branch;
            bool used = false;
            for (int w=0; w<words; ++w)
                while (left[w]) {
                    int i = w*64+first(left[w]);
                    used = true;
                    branch[w] ^= left[w] & -left[w];
                    left[w] &= left[w]-1;
                    for (int j=w; j<words; ++j) left[j] &= ~adj[i][j];
                }
            if (!used) return false;
        }
        for (int w=0; w<words; ++w)
            for (Word bits=branch[w]; bits; bits &= bits-1) {
                if (need==1) return true;
                int i = w*64+first(bits);
                pool[w] ^= bits & -bits;
                Pool next{};
                int count = 0;
                for (int j=0; j<words; ++j) {
                    next[j] = pool[j] & adj[i][j];
                    count += __builtin_popcountll(next[j]);
                }
                if (count>=need-1 && pack(next,need-1)) return true;
            }
        return false;
    }

    Record run() {
        int mass = 0;
        for (int i=0; i<25; ++i) {
            assert(g[i]<=full && !(g[i]>>i & 1));
            mass += size(g[i]);
            for (int j=0; j<i; ++j) {
                assert((g[i]>>j & 1)==(g[j]>>i & 1));
                if (g[i]>>j & 1) assert(!(g[i]&g[j]));
            }
        }
        assert(mass==134);
        maximal(0,full,0);
        words = (n+63)/64;
        Record result;
        result.rows = n;
        for (int i=0; i<n; ++i) {
            Word b = Word(1)<<(i%64);
            all[i/64] |= b;
            for (Mask s=row[i]; s; s &= s-1) at[first(s)][i/64] |= b;
        }
        std::fill_n(adj,n,all);
        for (int i=0; i<n; ++i) if (size(row[i])==7) {
            ++result.sevens;
            forbid(row[i]);
        }
        Pool plain = all;
        for (int i=0; i<n; ++i) if (emptyTag(i)) {
            result.reserved.push_back(row[i]);
            plain[i/64] ^= Word(1)<<(i%64);
        }
        result.eight = pack(plain,8);
        if (!result.reserved.empty()) {
            std::vector<Pool> start(adj,adj+n);
            for (Mask r : result.reserved) {
                std::copy(start.begin(),start.end(),adj);
                sixes(0,full ^ r,6);
                bool loop = false;
                for (int i=0; i<n; ++i) loop |= emptyTag(i);
                if (loop || pack(all,7)) result.pending.push_back(r);
            }
        }
        return result;
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned total = 0, tables = 0, eight = 0, reserved = 0, pending = 0;
    std::uint64_t rows = 0, sevens = 0;
    while (std::cin >> std::ws && !std::cin.eof()) {
        std::vector<Graph> batch;
        while (batch.size()<4096 && std::cin >> std::ws && !std::cin.eof()) {
            Graph g;
            for (auto& a : g) std::cin >> a;
            assert(std::cin);
            batch.push_back(g);
        }
        std::vector<Record> res(batch.size());
        #pragma omp parallel for schedule(dynamic,16)
        for (unsigned i=0; i<batch.size(); ++i) {
            Test t{batch[i],{}};
            res[i] = t.run();
        }
        for (const auto& a : res) {
            if (a.eight) std::cout << total << " eight\n";
            for (Mask r : a.reserved)
                std::cout << total << ' ' << r << ' ' <<
                    (std::find(a.pending.begin(),a.pending.end(),r)==a.pending.end() ?
                     "absent" : "pending") << '\n';
            ++total;
            tables += !a.reserved.empty();
            eight += a.eight;
            rows += a.rows;
            sevens += a.sevens;
            reserved += a.reserved.size();
            pending += a.pending.size();
        }
        std::cerr << total << ' ' << rows << ' ' << sevens << ' ' << eight << ' '
                  << tables << ' ' << reserved << ' ' << pending << '\n';
    }
    std::cout.flush();
    assert(std::cin.eof() && total && std::cout && std::cerr);
}
