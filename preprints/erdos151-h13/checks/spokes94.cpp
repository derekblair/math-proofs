// Check the 25/67 images for restorations at 129, 130 and 131 edges.
// With --68 the same 54-entry threshold covers 130 through 132.
// --free and --free68 test enlarged rows alone, with no entry threshold.
// --trace68 also writes the indices and leaf counts of nonempty
// pair searches to stderr, for an independent reconstruction.
// Indices of independent sevens precede the shorter maximal rows.
#ifdef NDEBUG
#error This check requires assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = unsigned;
using Word = std::uint64_t;
using Bits = std::array<Word,16>;
using Cut = std::array<Mask,25>;
constexpr Mask full = (1u<<25)-1;
int size(Mask m) { return __builtin_popcount(m); }
int first(Word m) { return __builtin_ctzll(m); }
void add(Bits& b, int i) { b[i/64] |= Word(1) << (i%64); }

struct Search {
    const Cut& g;
    const bool unrestricted;
    bool repeat = false;
    Mask rows[1024], selected[8];
    Bits miss[1024], common[1024], at[25]{};
    int n = 0, sevens = 0, words = 0;
    unsigned long long lists = 0;
    std::vector<std::array<Mask,8>> accepted;
    Search(const Cut& graph, bool wide) : g(graph), unrestricted(wide) {}

    void maximal(Mask row, Mask left, Mask excluded) {
        if (!left) {
            if (!excluded && (unrestricted || size(row) >= 5)) {
                assert(n<1024 && size(row)<=7);
                rows[n] = row;
                if (size(row)==7) std::swap(rows[sevens++],rows[n]);
                ++n;
            }
            return;
        }
        int v = first(left | excluded);
        for (Mask choices=left & (g[v] | (1u<<v)); choices; choices &= choices-1) {
            int i = first(choices);
            Mask bit = 1u<<i;
            left ^= bit;
            maximal(row | bit, left & ~g[i], excluded & ~g[i]);
            excluded |= bit;
        }
    }

    bool independent(Mask pool, int need) const {
        if (!need) return true;
        while (size(pool)>=need) {
            int i = first(pool);
            pool &= pool-1;
            if (independent(pool & ~g[i], need-1)) return true;
        }
        return false;
    }

    // Test every subset using the new vertex. A missed independent
    // set would extend the subset to nine.
    Mask rest[256];
    bool extend(int r, Mask row) {
        for (int s=(1<<r)-1; s>=0; --s) {
            Mask t = rest[s] & ~row;
            if (independent(t,8-size(s))) return false;
            rest[s+(1<<r)] = t;
        }
        return true;
    }

    // Remove up to the remaining number of entries. A subset which
    // fails the extension test can never be repaired by deletion.
    Mask enlarged[8];
    void shrink(int r, Mask row, Mask removable, int slack) {
        if (!extend(r,row)) return;
        selected[r] = row;
        if (r<7) shrink(r+1, enlarged[r+1], enlarged[r+1], slack);
        else {
            std::array<Mask,8> copy;
            std::copy(selected, selected+8, copy.begin());
            std::sort(copy.begin(),copy.end());
            accepted.push_back(copy);
        }
        if (slack)
            while (removable) {
                Mask bit = removable & -removable;
                removable ^= bit;
                shrink(r,row^bit,removable,slack-1);
            }
    }

    // Only later partners remain. Read the initialized word interval.
    void visit(const Bits& pool, int r, int slack, int start, int end, int count) {
        for (int w=start; w<end; ++w) {
            Word candidates = pool[w];
            while (candidates) {
                if (--count+r<7 && !repeat) return;
                int i = w*64+first(candidates);
                candidates &= candidates-1;
                int left = slack+size(rows[i])-7;
                if (left<0) continue;
                enlarged[r] = rows[i];
                if (r==7) {
                    ++lists;
                    shrink(0,enlarged[0],enlarged[0],unrestricted ? 0 : left);
                } else {
                    Bits next;
                    int total = 0;
                    for (int k=w; k<end; ++k) {
                        next[k] = pool[k] & common[i][k];
                        total += __builtin_popcountll(next[k]);
                    }
                    if (!total || (total+r<7 && !repeat)) continue;
                    int a=w, b=end;
                    while (!next[a]) ++a;
                    while (!next[b-1]) --b;
                    visit(next,r+1,left,a,b,total);
                }
            }
        }
    }

    // At depth r cover as much as possible by 7-r independent
    // classes of rows. Each class can supply at most one partner.
    // A repeatable row belongs to none. Every solution must use a
    // row outside the classes. Branch on the first such occurrence.
    Bits loops{};
    void colour(Bits pool, int r, int slack) {
        // Separate out repeatable rows before colouring. Once a row
        // occurs twice, any third row must hit every independent six
        // missed by the repeated row. Check this even for a third copy.
        if (repeat && r<7) {
            for (int w=0; w<words; ++w)
                for (Word t=pool[w] & loops[w]; t; t &= t-1) {
                    int i=64*w+first(t);
                    enlarged[r] = rows[i];
                    Bits next = pool;
                    if (r && enlarged[r-1]==rows[i]) {
                        for (int j=0; j<words; ++j)
                            for (Word m=next[j]; m; m &= m-1)
                                if (independent(full & ~(rows[i] | rows[64*j+first(m)]),6))
                                    next[j] ^= m & -m;
                    }
                    colour(next,r+1,slack+size(rows[i])-7);
                    pool[w] ^= t & -t;
                }
        }
        Bits branch = pool;
        if (r && r<7) {
            for (int w=0; w<words; ++w) branch[w] &= ~loops[w];
            for (int c=r; c<7; ++c) {
                Bits left = branch;
                bool took = false;
                for (int w=words-1; w>=0; --w)
                    while (left[w]) {
                        took = true;
                        int b = 63-__builtin_clzll(left[w]), i = w*64+b;
                        left[w] ^= Word(1)<<b;
                        branch[w] ^= Word(1)<<b;
                        for (int j=0; j<16; ++j) left[j] &= ~common[i][j];
                    }
                if (!took) break;
            }
            if (repeat) for (int w=0; w<words; ++w) branch[w] |= pool[w] & loops[w];
        }
        for (int w=0; w<words; ++w)
            for (Word t=branch[w]; t; t &= t-1) {
                int i=64*w+first(t);
                int left=slack+size(rows[i])-7;
                if (left<0) continue;
                enlarged[r] = rows[i];
                if (r==7) {
                    ++lists;
                    shrink(0,enlarged[0],enlarged[0],unrestricted ? 0 : left);
                } else {
                    Bits next;
                    int count = 0;
                    for (int j=0; j<16; ++j) {
                        next[j] = pool[j] & common[i][j];
                        count += __builtin_popcountll(next[j]);
                    }
                    if (count+r>=7)
                        colour(next,r+1,left);
                }
                pool[w] ^= t & -t;
            }
    }

    void signatures(Bits all) {
        for (int i=0; i<n; ++i)
            for (Mask m=rows[i]; m; m &= m-1) add(at[first(m)],i);
        for (int j=0; j<sevens; ++j) {
            miss[j] = all;
            for (Mask m=rows[j]; m; m &= m-1)
                for (int k=0; k<words; ++k) miss[j][k] &= ~at[first(m)][k];
        }
    }

    void run(int edges, bool coloured) {
        int mass = 0;
        for (int i=0; i<25; ++i) {
            assert(g[i]<=full && !(g[i]>>i & 1));
            mass += size(g[i]);
            for (int j=0; j<i; ++j) {
                assert((g[i]>>j & 1) == (g[j]>>i & 1));
                if (g[i]>>j & 1) assert(!(g[i] & g[j]));
            }
        }
        assert(mass==2*edges);
        maximal(0,full,0);
        words = (n+63)/64;
        Bits all{};
        for (int i=n-1; i>=0; --i) {
            common[i] = all;
            add(all,i);
            if (unrestricted) add(common[i],i);
        }
        signatures(all);
        // Order the sevens by decreasing number of missed rows.
        std::pair<int,Mask> order[1024];
        for (int i=0; i<sevens; ++i) {
            int c = 0;
            for (int k=0; k<words; ++k) c += __builtin_popcountll(miss[i][k]);
            order[i] = {-c,rows[i]};
        }
        std::sort(order,order+sevens);
        for (int i=0; i<sevens; ++i) rows[i] = order[i].second;
        for (auto& a : at) a.fill(0);
        // Colouring can change the order of the next choices. In that
        // mode the compatible pairs are needed in both directions.
        if (coloured) std::fill_n(common,n,all);
        signatures(all);
        // No two partners may miss the same independent seven.
        for (int j=0; j<sevens; ++j)
            for (int w=0; w<words; ++w)
                for (Word bits=miss[j][w]; bits; bits &= bits-1) {
                    int i = w*64+first(bits);
                    if (coloured) {
                        for (int k=0; k<16; ++k) common[i][k] &= ~miss[j][k];
                    } else {
                        for (int k=w; k<words; ++k) common[i][k] &= ~miss[j][k];
                    }
                }
        // The diagonal survives exactly when a row hits every seven.
        // In that case the number of distinct candidates need not
        // bound the length of a list. The old search uses union >= 9.
        if (unrestricted) {
            for (int i=0; i<n; ++i) if ((common[i][i/64] >> (i%64)) & 1) {
                add(loops,i);
                repeat = true;
            }
        } else for (int i=0; i<n; ++i)
            for (int k=coloured ? 0 : i/64; k<words; ++k)
                for (Word m=common[i][k]; m; m &= m-1)
                    if (size(rows[i] | rows[64*k+first(m)])<9)
                        common[i][k] ^= m & -m;
        rest[0] = full;
        if (coloured) colour(all,0,unrestricted ? 56 : 2);
        else visit(all,0,unrestricted ? 56 : 2,0,words,n);
        std::sort(accepted.begin(),accepted.end());
        accepted.erase(std::unique(accepted.begin(),accepted.end()),accepted.end());
    }
};

int main(int argc, char** argv) {
    const bool coloured = argc>1 && std::string(argv[1]) == "--colour";
    if (coloured) { --argc; ++argv; }
    const std::string mode = argc == 2 ? argv[1] : "";
    const bool unrestricted = mode == "--free" || mode == "--free68";
    const bool trace = mode == "--trace68";
    if (argc > 2 || (argc == 2 && mode != "--68" && !unrestricted && !trace)) {
        std::cerr << "usage: spokes94 [--colour] [--68 | --trace68 | --free | --free68]\n";
        return 2;
    }
    const int edges = trace || mode == "--68" || mode == "--free68" ? 68 : 67;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned total = 0, candidates = 0, accepted = 0, repeats = 0;
    unsigned long long lists = 0, masks = 0;
    while (std::cin >> std::ws && !std::cin.eof()) {
        std::vector<Cut> batch;
        while (batch.size()<4096 && std::cin >> std::ws && !std::cin.eof()) {
            Cut g;
            for (auto& x : g) std::cin >> x;
            assert(std::cin);
            batch.push_back(g);
        }
        std::vector<std::vector<std::array<Mask,8>>> out(batch.size());
        std::vector<unsigned long long> hits(trace ? batch.size() : 0);
        #pragma omp parallel for schedule(dynamic,16) reduction(+:lists,candidates,repeats,masks)
        for (unsigned i=0; i<batch.size(); ++i) {
            Search check(batch[i],unrestricted);
            check.run(edges,coloured);
            masks += check.n;
            repeats += check.repeat;
            candidates += check.lists>0;
            if (trace) hits[i] = check.lists;
            lists += check.lists;
            out[i] = std::move(check.accepted);
        }
        if (trace) for (unsigned i=0; i<batch.size(); ++i)
            if (hits[i]) std::cerr << "candidate " << total+i << ' ' << hits[i] << '\n';
        for (unsigned i=0; i<batch.size(); ++i)
            for (auto rows : out[i]) {
                ++accepted;
                std::cout << total+i;
                for (auto m : rows) std::cout << ' ' << m;
                std::cout << '\n';
            }
        total += batch.size();
        std::cerr << total << ' ' << candidates << ' ' << lists << ' ' << accepted;
        if (unrestricted) std::cerr << ' ' << masks << ' ' << repeats;
        std::cerr << '\n';
    }
    std::cout.flush();
    assert(std::cin.eof() && total && std::cout && std::cerr);
}
