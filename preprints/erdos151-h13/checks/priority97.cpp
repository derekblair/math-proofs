// The degree-five priority stream at order 25, size 68.
// --cores < 1940.in > 1940.cores   (input from outer96.py 19 40)
// --range 128 640 < 1940.cores     (or omit --range for all inputs)
#define RESTORE_ONLY
#include "replay74.cpp"
#include "number94.hpp"
#include <charconv>
#include <map>
#include <set>
#include <string_view>

constexpr int order = 19;
constexpr unsigned total = 172534;

static void validate(const Graph& g, int edges) {
    int sum = 0;
    for (unsigned i = 0; i < g.size(); ++i) {
        assert(g[i] < (1u << g.size()) && !(g[i] >> i & 1));
        sum += size(g[i]);
        for (unsigned j = 0; j < i; ++j) {
            assert((g[i] >> j & 1) == (g[j] >> i & 1));
            if (g[i] >> j & 1) assert(!(g[i] & g[j]));
        }
    }
    assert(sum == 2*edges);
}

static void write(const std::set<Graph>& tables) {
    for (const Graph& g : tables) {
        for (Mask x : g) std::cout << x << ' ';
        std::cout << '\n';
    }
    std::cout.flush();
    assert(std::cout);
}

// Use the same extension, minimum and numbering rules as restore94.cpp for
// the two earlier stages. The sorted set fixes the meaning of each interval.
static void cores() {
    std::map<std::pair<int,int>, std::vector<Graph>> known;
    for (int stage : {14, 19, 25}) {
        int n, e, k, slope, parts;
        std::cin >> n >> e >> k >> slope >> parts;
        assert(std::cin && n == stage && parts > 0);
        if (n == 25) {
            int q, c, count;
            std::cin >> q >> c >> count;
            assert(std::cin && e == 68 && k == 6 && slope == 10 && parts == 1);
            assert(q == 19 && c == 40 && count == -1);
            std::cin >> std::ws;
            assert(std::cin.eof());
            return;
        }
        std::set<Graph> images;
        while (parts--) {
            int q, c, count;
            std::cin >> q >> c >> count;
            assert(std::cin && 0 < q && q < n && (count == -1 || count > 0));
            assert((count == -1) == (known.count({q,c}) != 0));
            auto& inputs = known[{q,c}];
            if (count > 0) {
                inputs.resize(count, Graph(q));
                for (auto& g : inputs) {
                    for (auto& x : g) std::cin >> x;
                    assert(std::cin);
                }
            }
            const int d = n-1-q, bound = 2*c + 2*d*d - slope*d;
            assert(bound*n <= 2*e*(n-slope));
            #pragma omp parallel
            {
                std::set<Graph> local;
                Graph g(n);
                #pragma omp for schedule(dynamic)
                for (unsigned i = 0; i < inputs.size(); ++i) {
                    const auto& core = inputs[i];
                    validate(core, c);
                    Extensions search(core, k, d, e-c-d, [&](const Mask* rows) {
                        std::copy(core.begin(), core.end(), g.begin());
                        g.back() = ((1u << d)-1) << q;
                        for (int j = 0; j < d; ++j) {
                            g[q+j] = rows[j] | (1u << (n-1));
                            for (Mask s = rows[j]; s; s &= s-1)
                                g[first(s)] |= 1u << (q+j);
                        }
                        for (Mask row : g) {
                            int degree = size(row), left = e;
                            for (Mask s = row; s; s &= s-1) left -= size(g[first(s)]);
                            if (2*left + 2*degree*degree - slope*degree < bound) return;
                        }
                        Number label{g, {}};
                        label.visit({}, 1);
                        local.insert(std::move(label.best));
                    });
                }
                #pragma omp critical
                images.merge(local);
            }
        }
        std::cerr << n << " total " << images.size() << std::endl;
        if (n == 14) {
            assert(e == 23 && images.size() == 1588);
            known[{n,e}].assign(images.begin(), images.end());
        } else {
            assert(e == 40 && images.size() == total);
            write(images);
        }
    }
}

constexpr Mask full = (1u << order)-1;

struct Row {
    Mask mask;
    int spare;
};

struct Search {
    std::vector<unsigned char> alpha = std::vector<unsigned char>(full+1);
    std::vector<Row> rows, groups[7];
    std::vector<Mask> sixes;
    std::vector<Pool> partners;
    int begin[7], stop[7], end[7];
    Word interval[7];
    Mask chosen[5], missed[32];
    std::set<Graph> images;
    Word leaves = 0, priority = 0;

    // The score is 86 + 2*(d-5)^2 - 2*sum(deg(w)-5 : w adjacent).
    // It must be at least 80 at degree five, at least 82 otherwise.
    static int limit(int d) { return 2 + (d-5)*(d-5) + (d == 5); }

    void prepare(const Graph& core) {
        for (auto& group : groups) group.clear();
        sixes.clear();
        groups[0].push_back({0, limit(1)});
        for (Mask m = 1; m <= full; ++m) {
            Mask rest = m & (m-1);
            int a = std::max<int>(alpha[rest], 1 + alpha[rest & ~core[first(m)]]);
            assert(a <= 6);
            alpha[m] = a;
            if (a != size(m)) continue;
            // For a spoke with row R, d = 1 + |R|. Its root neighbor
            // contributes zero. Every v in R contributes deg_core(v)-4
            // plus the number of other rows containing v. Charge the
            // latter as pair overlaps in finish after choosing five rows.
            if (a == 6) sixes.push_back(m);
            int spare = limit(a+1);
            for (Mask r = m; r; r &= r-1) spare -= size(core[first(r)])-4;
            if (spare >= 0) groups[a].push_back({m,spare});
        }
        rows.clear();
        for (int i = 0; i <= 6; ++i) {
            begin[i] = rows.size();
            rows.insert(rows.end(), groups[i].begin(), groups[i].end());
            stop[i] = rows.size();
            end[i] = (stop[i]+63)/64*64;
            assert(end[i] <= 4096);
            rows.resize(end[i], {0,-1});
            interval[i] = 0;
            for (int w = begin[i]/64; w < end[i]/64; ++w) interval[i] |= Word(1) << w;
        }
        assert(rows.size() <= 4096);
        int words = (end[6]+63)/64;
        partners.resize(end[6]);
        Pool at[order]{}, all{};
        for (int i = 0; i < end[6]; ++i)
            if (rows[i].spare >= 0) add(all,i);
        for (int i = 0; i < end[6]; ++i) {
            for (Mask s = rows[i].mask; s; s &= s-1) add(at[first(s)],i);
            auto& row = partners[i];
            std::fill_n(row.data(), i/64, 0);
            std::copy(all.begin()+i/64, all.begin()+words, row.begin()+i/64);
            row[i/64] &= ~Word(0) << (i%64);
        }
        // Missing the same independent six would give an independent
        // eight. Include *all* independent sixes, even those rejected
        // as candidate rows. Preserve a possible repeated row.
        for (Mask m : sixes) {
            Pool hit{};
            for (Mask s = m; s; s &= s-1) {
                const auto& col = at[first(s)];
                for (int w = 0; w < words; ++w) hit[w] |= col[w];
            }
            for (int w = 0; w < words; ++w) {
                Word missing = all[w] & ~hit[w];
                for (; missing; missing &= missing-1) {
                    int i = 64*w + first(missing);
                    if (i >= end[6]) break;
                    for (int j = w; j < words; ++j) partners[i][j] &= hit[j];
                }
            }
        }
    }

    void emit(const Graph& core) {
        ++leaves;
        Graph g(25);
        std::copy(core.begin(), core.end(), g.begin());
        g[24] = 31u << order;
        for (int j = 0; j < 5; ++j) {
            g[order+j] = chosen[j] | (1u << 24);
            for (Mask s = chosen[j]; s; s &= s-1) g[first(s)] |= 1u << (order+j);
        }
        // All roots attaining 80 must have degree five. This also
        // rejects ties with an earlier branch on four or seven neighbors.
        for (Mask row : g) {
            int degree = size(row), sum = 0;
            assert(degree <= 7);
            for (Mask s = row; s; s &= s-1) sum += size(g[first(s)])-5;
            if (sum > limit(degree)) return;
        }
        ++priority;
        Number label{g, {}};
        label.visit({}, 1);
        images.insert(std::move(label.best));
    }

    // Test only complete cliques of the pair graph. A subset of r spokes
    // leaves the complement of its row union, with cap 7-r. Singletons
    // use cap six, and pairs were checked by the disjoint miss test.
    void finish(const Graph& core, int a, int b, int c, int d, int e) {
        int pick[] = {a,b,c,d,e};
        for (int i = 0; i < 5; ++i) chosen[i] = rows[pick[i]].mask;
        for (int i = 0; i < 5; ++i) {
            int slack = rows[pick[i]].spare;
            for (int j = 0; j < 5; ++j)
                if (i != j) slack -= size(chosen[i] & chosen[j]);
            if (slack < 0) return;
        }
        for (int subset = 1; subset < 32; ++subset) {
            missed[subset] = missed[subset & (subset-1)] & ~chosen[first(subset)];
            if (size(subset) >= 3 && alpha[missed[subset]] + size(subset) > 7)
                return;
        }
        emit(core);
    }

    // The last two rows have sizes 5 or 6: four rows of size at most
    // four and one of size six would give at most 22 entries. After
    // choosing the third row the sum fixes both these sizes.
    void last(const Graph& core, int a, int b, int c, int sum,
              const Pool& pool, Word active) {
        int p = sum == 12 ? 6 : 5, q = sum == 10 ? 5 : 6;
        Word left = active & interval[p], right = active & interval[q];
        if (!left || !right) return;
        Pool common;
        Word live = 0;
        for (Word m = left | right; m; m &= m-1) {
            int w = first(m);
            common[w] = pool[w] & partners[c][w];
            live |= Word(common[w] != 0) << w;
        }
        right &= live;
        if (!right) return;
        for (Word m = left & live; m; m &= m-1) {
            int w = first(m);
            for (Word ds = common[w]; ds; ds &= ds-1) {
                int d = 64*w + first(ds);
                for (Word r = right; r; r &= r-1) {
                    int k = first(r);
                    for (Word es = common[k] & partners[d][k]; es; es &= es-1)
                        finish(core, a, b, c, d, 64*k + first(es));
                }
            }
        }
    }

    void triples(const Graph& core, int a, int b, int sum) {
        // Keep a bit for each nonempty word of the pool. The third row
        // has size >=4, and its size must leave a sum in [10,12].
        int lo = std::max({4, size(rows[b].mask), sum-12}), hi = sum/3;
        if (lo > hi) return;
        Pool pool;
        Word active = 0;
        for (int w = begin[lo]/64; w < end[6]/64; ++w) {
            pool[w] = partners[a][w] & partners[b][w];
            active |= Word(pool[w] != 0) << w;
        }
        for (int s = lo; s <= hi; ++s)
            for (Word m = active & interval[s]; m; m &= m-1) {
                int w = first(m);
                for (Word cs = pool[w]; cs; cs &= cs-1)
                    last(core, a, b, 64*w + first(cs), sum-s, pool, active);
            }
    }

    void run(const Graph& core) {
        validate(core,40);
        prepare(core);
        missed[0] = full;
        // Size, then mask order. Include diagonal partners whenever
        // repetition is possible. Each unchosen row can use at most six.
        for (int s = 0; s <= 4; ++s) {
            int lo = std::max(s, 5-s), hi = (23-s)/4;
            for (int i = begin[s]; i < stop[s]; ++i) {
                for (int w = begin[lo]/64; w < end[hi]/64; ++w)
                    for (Word js = partners[i][w]; js; js &= js-1) {
                        int j = 64*w + first(js);
                        triples(core, i, j, 23-s-size(rows[j].mask));
                    }
            }
        }
    }
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc == 2 && std::string_view(argv[1]) == "--cores") {
        cores();
        return 0;
    }
    unsigned begin = 0, end = total;
    auto parse = [](std::string_view s, unsigned& value) {
        auto r = std::from_chars(s.data(), s.data()+s.size(), value);
        return r.ec == std::errc{} && r.ptr == s.data()+s.size();
    };
    if (argc != 1 && !(argc == 4 && std::string_view(argv[1]) == "--range" &&
                         parse(argv[2],begin) && parse(argv[3],end) &&
                         begin < end && end <= total)) {
        std::cerr << "usage: priority97 [--cores | --range begin end]\n";
        return 2;
    }
    std::vector<Graph> inputs(total, Graph(order));
    for (unsigned i = 0; i < total; ++i) {
        for (auto& x : inputs[i]) std::cin >> x;
        assert(std::cin && (!i || inputs[i-1] < inputs[i]));
    }
    std::cin >> std::ws;
    assert(std::cin.eof());
    std::cerr << "range " << begin << ' ' << end << " of " << total << std::endl;
    std::set<Graph> output;
    Word leaves = 0, priority = 0;
    #pragma omp parallel reduction(+:leaves,priority)
    {
        Search search;
        #pragma omp for schedule(dynamic)
        for (unsigned i = begin; i < end; ++i) search.run(inputs[i]);
        leaves += search.leaves;
        priority += search.priority;
        #pragma omp critical
        output.merge(search.images);
    }
    std::cerr << "spoke checks " << leaves << " priority lists " << priority
              << " tables " << output.size() << std::endl;
    write(output);
}
