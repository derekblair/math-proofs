// Restore independent neighbor rows at an exact budget. With t = -1,
// enumerate all tuples of maximal rows instead, ignoring their sizes.
// At orders 25 and 26 find the maximum number of compatible spokes.
// The extension search queries independence numbers on induced subsets.
// Mask indexes vertices and Pool indexes rows, with capacity checks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <functional>
#include <vector>

#ifdef NDEBUG
#error "Run this checker with assertions enabled"
#endif

using Mask = unsigned;
using Word = std::uint64_t;
using Graph = std::vector<Mask>;
using Pool = std::array<Word, 64>;

static int size(Mask s) { return __builtin_popcount(s); }
static int first(Word s) { return __builtin_ctzll(s); }
static void add(Pool& a, int i) { a[i / 64] |= Word(1) << (i % 64); }

struct Extensions {
    using Visitor = std::function<void(const Mask*)>;
    Visitor visitList;
    int k, degree;
    bool grow;
    std::vector<unsigned char> alpha;
    std::vector<Mask> rows;
    std::vector<Pool> compatible;
    int end[8] = {};
    Mask chosen[7], missed[8][128];

    Extensions(const Graph& g, int cap, int d, int t, Visitor emit = {}) :
        visitList(emit), k(cap), degree(d), grow(t == -1) {
        if (grow) t = k*d;
        assert(g.size() <= 21 && 1 <= k && k <= 7);
        assert(1 <= d && d <= 7 && 0 <= t && t <= d*k);
        Mask full = (1u << g.size()) - 1;
        alpha.resize(full + 1);
        std::vector<Mask> group[8];
        group[0].push_back(0);
        for (Mask s = 1; s <= full; ++s) {
            // Omit the first vertex, or take it and omit all its neighbors.
            Mask rest = s & (s - 1);
            int a = std::max<int>(alpha[rest], 1 + alpha[rest & ~g[first(s)]]);
            assert(a <= k);
            alpha[s] = a;
            if (a != size(s)) continue;
            if (grow) {
                Mask covered = s;
                for (Mask v = s; v; v &= v-1) covered |= g[first(v)];
                if (covered != full) continue;
            }
            group[a].push_back(s);
        }
        for (int a = 0; a <= k; ++a) {
            rows.insert(rows.end(), group[a].begin(), group[a].end());
            end[a] = rows.size();
        }
        // An independent k-set disjoint from two rows would make k+2.
        // Leave i itself in the suffix if repeating this row is allowed.
        int m = rows.size();
        assert(m <= 64 * 64);
        compatible.resize(m);
        for (int i = 0; i < m; ++i) {
            Mask left = full ^ rows[i];
            for (int j = i; j < m; ++j)
                if (alpha[left & ~rows[j]] < k) add(compatible[i], j);
        }
        Pool pool;
        pool.fill(~Word(0));
        missed[0][0] = full;
        visit(pool, 0, t, 0);
    }

    // missed[r][s] contains the core vertices avoided by the subset s
    // of the first r spokes. Only subsets including the new spoke are new.
    bool extend(int r, Mask row) {
        int span = 1 << r;
        for (int s = span - 1; s >= 0; --s) {
            Mask old = missed[r][s], rest = old & ~row;
            if (alpha[rest] + size(s) + 1 > k + 1) return false;
            missed[r+1][s] = old;
            missed[r+1][s + span] = rest;
        }
        return true;
    }

    void visit(const Pool& pool, int r, int t, int start) {
        // The smallest of the remaining row sizes is at most their
        // average. Every other row can use at most k budget units.
        int left = degree - r;
        int minimum = grow ? 0 : t - k*(left - 1);
        int lo = std::max(start, minimum > 0 ? end[minimum-1] : 0);
        int hi = end[t / left];
        for (int w = lo / 64; w*64 < hi; ++w) {
            Word options = pool[w];
            if (w == lo / 64) options &= ~Word(0) << (lo % 64);
            for (; options; options &= options - 1) {
                int i = w*64 + first(options);
                if (i >= hi) break;
                int next = grow ? k*(left - 1) : t - size(rows[i]);
                Pool reduced;
                if (left > 1) {
                    // Check whole words covering the next interval.
                    // The recursive call enforces its exact endpoints.
                    int last = end[next / (left - 1)];
                    int need = grow ? 0 : next - k*(left - 2);
                    int firstWord = std::max(i, need > 0 ? end[need-1] : 0) / 64;
                    Word possible = 0;
                    int j = w;
                    for (; j*64 < last; ++j) {
                        reduced[j] = pool[j] & compatible[i][j];
                        if (j >= firstWord) possible |= reduced[j];
                    }
                    if (!possible) continue;
                    // Later calls only read words at or after w.
                    for (; j*64 < end[k]; ++j)
                        reduced[j] = pool[j] & compatible[i][j];
                }
                if (!extend(r, rows[i])) continue;
                chosen[r] = rows[i];
                if (left == 1) {
                    assert(next == 0);
                    if (visitList) {
                        visitList(chosen);
                        continue;
                    }
                    for (int a = 0; a < degree; ++a) std::cout << chosen[a] << ' ';
                    std::cout << '\n';
                } else visit(reduced, r+1, next, i);
            }
        }
    }
};

#ifndef RESTORE_ONLY
struct Spokes {
    std::vector<Mask> rows;
    std::vector<Pool> compatible;
    int words, best = 0;

    // Given the current independent set, branch on an available vertex
    // or one of its neighbors. Any maximal extension takes one of them.
    // The excluded set prevents duplicates and nonmaximal leaves.
    void maximal(const Graph& g, Mask selected, Mask possible, Mask excluded) {
        if (!possible) {
            if (!excluded) rows.push_back(selected);
            return;
        }
        Mask pivot = first(possible | excluded);
        Mask options = possible & (g[pivot] | (1u << pivot));
        for (; options; options &= options - 1) {
            Mask v = first(options), bit = 1u << v;
            possible ^= bit;
            maximal(g, selected | bit, possible & ~g[v], excluded & ~g[v]);
            excluded |= bit;
        }
    }

    bool loop = false;
    explicit Spokes(const Graph& g, bool at66 = false) {
        assert(g.size() == 25 || g.size() == 26);
        maximal(g, 0, (1u << g.size()) - 1, 0);
        int m = rows.size();
        assert(0 < m && m <= 64 * 64);
        words = (m + 63) / 64;
        Pool full{};
        for (int i = 0; i < m; ++i) {
            assert(size(rows[i]) <= 7);
            add(full, i);
        }
        // Each independent seven-set forbids every pair missing it.
        // Erase those complete subgraphs from the compatibility graph.
        compatible.assign(m, full);
        for (Mask s : rows) {
            if (size(s) != 7) continue;
            Pool hit{};
            for (int i = 0; i < m; ++i)
                if (s & rows[i]) add(hit, i);
            for (int i = 0; i < m; ++i) {
                if (s & rows[i]) continue;
                for (int w = 0; w < words; ++w) compatible[i][w] &= hit[w];
            }
        }
        // Original windows exclude every loop. In the 66-edge
        // window a pair must cover nine positions at order 34.
        for (int i = 0; i < m; ++i)
            if (compatible[i][i / 64] & (Word(1) << (i % 64))) loop = true;
        assert(!loop || at66);
        if (loop) {
            for (int i = 0; i < m; ++i)
                for (int j = 0; j < m; ++j)
                    if (size(rows[i] | rows[j]) < 9)
                        compatible[i][j/64] &= ~(Word(1) << (j%64));
        }
        largest(full, m, 0);
        assert(1 <= best && best < (at66 ? 9 : 7));
    }

    void largest(Pool& pool, int remaining, int used) {
        best = std::max(best, used);
        for (int w = 0; w < words; ++w)
            while (pool[w]) {
                if (used + remaining <= best) return;
                int i = w*64 + first(pool[w]);
                pool[w] &= pool[w] - 1;
                --remaining;
                Pool next;
                int count = 0;
                for (int j = 0; j < words; ++j) {
                    next[j] = pool[j] & compatible[i][j];
                    count += __builtin_popcountll(next[j]);
                }
                if (used + 1 + count > best) largest(next, count, used + 1);
            }
    }
};

int main() {
    int n, k, d, t;
    while (std::cin >> n >> k >> d >> t) {
        assert(0 < n && n <= 26);
        Graph g(n);
        for (auto& row : g) std::cin >> row;
        assert(std::cin);
        for (int i = 0; i < n; ++i) {
            assert(g[i] < (1u << n) && !(g[i] & (1u << i)));
            for (int j = 0; j < i; ++j) {
                assert(((g[i] >> j) & 1) == ((g[j] >> i) & 1));
                if ((g[i] >> j) & 1) assert(!(g[i] & g[j]));
            }
        }
        if (n == 25 && d == 8) {
            Spokes result(g, true);
            std::cout << result.loop << ' ' << result.best << '\n';
        } else if (n == 25 || n == 26) std::cout << Spokes(g).best << '\n';
        else Extensions(g, k, d, t);
        std::cout << ".\n" << std::flush;
    }
}
#endif
