// Restore assigned 25/68 tables on either of the last two core families.
// priority99 18 34 [--range begin end] < 1834.cores > 1834.tables
// priority99 19 39 [--range begin end] < 1939.cores > 1939.tables
// Input in restore94 order. A range is half-open, zero based.
#define RESTORE_ONLY
#include "replay74.cpp"
#include "number94.hpp"
#include "extreme99.hpp"
#include <charconv>
#include <set>
#include <string_view>

namespace {
struct Row {
    Mask mask;
    int spare;
};

template<int Q, int E>
struct Search {
    static constexpr int D = 24-Q, budget = 68-E-D;
    static constexpr Mask full = (1u<<Q)-1;
    static_assert((D==5 && budget==24) || (D==6 && budget==28));
    std::vector<unsigned char> alpha = std::vector<unsigned char>(full+1);
    std::vector<Row> groups[7], rows;
    std::vector<Mask> sixes;
    std::vector<Pool> partners;
    int begin[7], stop[7];
    Word group[7];
    Pool initial;
    Mask chosen[D], missed[1<<D];
    int spare[D+1][D];
    std::set<Graph> images;
    Word complete = 0, assigned = 0;

    // The sum of (neighbor degree - 5) may reach this limit. It is
    // equivalent to requiring score >= 80 (18/34) or >= 78 (19/39),
    // reserving equality for degrees 5 through D.
    static int limit(int d) {
        return (8-D) + (d-5)*(d-5) + (5<=d && d<=D);
    }

    void prepare(const Graph& core) {
        int charge[Q], mass = 0;
        for (int i=0; i<Q; ++i) {
            assert(core[i]<=full && !(core[i]>>i & 1));
            for (int j=0; j<i; ++j) {
                assert((core[i]>>j & 1) == (core[j]>>i & 1));
                if (core[i]>>j & 1) assert(!(core[i] & core[j]));
            }
            charge[i] = size(core[i])-4;
            mass += size(core[i]);
        }
        assert(mass==2*E);
        for (auto& g : groups) g.clear();
        sixes.clear();
        groups[0].push_back({0,limit(1)-(D-5)});
        for (Mask m=1; m<=full; ++m) {
            Mask rest = m & (m-1);
            int k = std::max<int>(alpha[rest],1 + alpha[rest & ~core[first(m)]]);
            assert(k<=6);
            alpha[m] = k;
            if (k != size(m)) continue;
            // Include every independent six as a test, even when it
            // cannot itself be chosen as a row.
            if (k==6) sixes.push_back(m);
            int slack = limit(k+1)-(D-5);
            for (Mask r=m; r; r &= r-1) slack -= charge[first(r)];
            if (slack>=0) groups[k].push_back({m,slack});
        }
        // Separate lengths at word boundaries so a partial search
        // can select the relevant groups without scanning whole pools.
        initial.fill(0);
        Pool at[Q]{};
        rows.clear();
        for (int k=0; k<=6; ++k) {
            begin[k] = rows.size();
            rows.insert(rows.end(), groups[k].begin(), groups[k].end());
            stop[k] = rows.size();
            rows.resize((stop[k]+63)/64*64, {0,-1});
            assert(rows.size()<=4096);
            group[k] = 0;
            for (int i=begin[k]; i<stop[k]; ++i) {
                group[k] |= Word(1)<<(i/64);
                add(initial,i);
                for (Mask m=rows[i].mask; m; m &= m-1) add(at[first(m)],i);
            }
        }
        int words = rows.size()/64;
        partners.resize(rows.size());
        for (int i=0; i<64*words; ++i) {
            auto& row = partners[i];
            std::fill_n(row.begin(), i/64, 0);
            std::copy(initial.begin()+i/64,initial.begin()+words,row.begin()+i/64);
            row[i/64] &= ~Word(0) << (i%64); // repetitions are allowed
        }
        // Two rows missing the same six would give an independent eight.
        for (Mask six : sixes) {
            Pool hit{};
            for (Mask m=six; m; m &= m-1) {
                const auto& col = at[first(m)];
                for (int w=0; w<words; ++w) hit[w] |= col[w];
            }
            for (int w=0; w<words; ++w)
                for (Word v=initial[w] & ~hit[w]; v; v &= v-1) {
                    auto& row = partners[64*w+first(v)];
                    for (int j=w; j<words; ++j) row[j] &= hit[j];
                }
        }
    }

    // Check just the subsets using the newly chosen spoke. A set
    // of j spokes and vertices missed by all of them may have size at
    // most seven. Pairs were checked above. Also charge each pairwise
    // intersection to both spokes as soon as the second one is chosen.
    template<int P>
    bool extend(const Row& row) {
        int left = row.spare;
        for (int j=0; j<P; ++j) {
            int t = size(row.mask & chosen[j]);
            left -= t;
            int u = spare[P][j]-t;
            if (u<0) return false;
            spare[P+1][j] = u;
        }
        if (left<0) return false;
        for (int s=(1<<P)-1; s>=0; --s) {
            Mask rest = missed[s] & ~row.mask;
            if (size(s)>=2 && size(s)+alpha[rest]>6) return false;
            missed[(1<<P)+s] = rest;
        }
        spare[P+1][P] = left;
        chosen[P] = row.mask;
        return true;
    }

    void finish(const Graph& core) {
        ++complete;
        Graph g(25);
        std::copy(core.begin(),core.end(),g.begin());
        g[24] = ((1u<<D)-1)<<Q;
        for (int i=0; i<D; ++i) {
            g[Q+i] = chosen[i] | (1u<<24);
            for (Mask m=chosen[i]; m; m &= m-1) g[first(m)] |= 1u<<(Q+i);
        }
        // Recheck the score at every vertex of the reconstructed graph.
        for (Mask row : g) {
            int d = size(row), t = 0;
            assert(d<=7);
            for (Mask s=row; s; s &= s-1) t += size(g[first(s)])-5;
            if (t>limit(d)) return;
        }
        ++assigned;
        Number label{g,{}};
        label.visit({},1);
        images.insert(std::move(label.best));
    }

    // A nondecreasing list with R rows still to choose must start
    // between sum-6*(R-1) and floor(sum/R). Keep only words where a
    // subsequent row could occur, including longer lengths than this one.
    template<int R>
    void visit(const Graph& core, int sum, int minimum, const Pool& pool, Word active) {
        int lo = R==1 ? sum : std::max(minimum,sum-6*(R-1));
        for (int s=lo; s<=sum/R; ++s)
            for (Word m=active & group[s]; m; m &= m-1) {
                int w = first(m);
                for (Word choices=pool[w]; choices; choices &= choices-1) {
                    int i = 64*w+first(choices);
                    if (!extend<D-R>(rows[i])) continue;
                    if constexpr (R==1) {
                        finish(core);
                    } else {
                        int next = std::max(s,sum-s-6*(R-2));
                        if (begin[next]==4096) continue;
                        Word candidate = active & (~Word(0) << (begin[next]/64));
                        Pool reduced;
                        Word live = 0;
                        for (Word r=candidate; r; r &= r-1) {
                            int j = first(r);
                            reduced[j] = pool[j] & partners[i][j];
                            live |= Word(reduced[j]!=0)<<j;
                        }
                        if (live) visit<R-1>(core,sum-s,next,reduced,live);
                    }
                }
            }
    }

    void run(const Graph& core) {
        prepare(core);
        Word active = 0;
        for (Word m : group) active |= m;
        missed[0] = full;
        visit<D>(core,budget,0,initial,active);
    }
};

template<int Q, int E>
int run(unsigned begin, unsigned end, unsigned total, bool extremes = false, bool tail = false) {
    std::vector<Graph> cores(total,Graph(Q));
    for (unsigned i=0; i<total; ++i) {
        for (auto& x : cores[i]) std::cin >> x;
        assert(std::cin && (!i || cores[i-1]<cores[i]));
    }
    std::cin >> std::ws;
    assert(std::cin.eof());
    if (tail) {
        assert(Q==18 && total==160573);
        auto other = [](const Graph& g) {
            return extreme(g) || std::any_of(g.begin(),g.end(),[](Mask x){ return size(x)==1; });
        };
        auto start = cores.begin()+2048;
        auto stop = std::remove_if(start,cores.end(),other);
        cores = std::vector<Graph>(start,stop);
        total = cores.size();
        assert(total==156000 && end<=total);
        std::cerr << "remaining ";
    }
    std::cerr << Q << '/' << E << " range " << begin << ' ' << end << " of " << total << std::endl;
    if (extremes) {
        assert(Q==18 && begin==0 && end==total);
        cores.erase(std::remove_if(cores.begin(),cores.end(),
                    [](const Graph& g){return !extreme(g);}),cores.end());
        end=cores.size();
        std::cerr << "extreme inputs " << end << std::endl;
    }
    std::set<Graph> tables;
    Word complete = 0, assigned = 0;
    #pragma omp parallel reduction(+:complete,assigned)
    {
        Search<Q,E> search;
        #pragma omp for schedule(dynamic)
        for (unsigned i=begin; i<end; ++i) search.run(cores[i]);
        complete += search.complete;
        assigned += search.assigned;
        #pragma omp critical
        tables.merge(search.images);
    }
    std::cerr << "spoke checks " << complete
              << " assigned lists " << assigned << " tables " << tables.size() << std::endl;
    for (const auto& g : tables) {
        for (Mask m : g) std::cout << m << ' ';
        std::cout << '\n';
    }
    std::cout.flush();
    assert(std::cout);
    return 0;
}
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    auto parse = [](std::string_view s, unsigned& n) {
        auto r = std::from_chars(s.data(),s.data()+s.size(),n);
        return r.ec==std::errc{} && r.ptr==s.data()+s.size();
    };
    unsigned q=0, c=0, begin=0, end=0;
    if (argc==6 && std::string_view(argv[1])=="18" && std::string_view(argv[2])=="34"
                && std::string_view(argv[3])=="--remaining" && parse(argv[4],begin)
                && parse(argv[5],end) && begin<end && end<=156000)
        return run<18,34>(begin,end,160573,false,true);
    if (argc==4 && std::string_view(argv[1])=="18" && std::string_view(argv[2])=="34"
                && std::string_view(argv[3])=="--extreme")
        return run<18,34>(0,160573,160573,true);
    if ((argc==3 || argc==6) && parse(argv[1],q) && parse(argv[2],c) &&
        ((q==18 && c==34) || (q==19 && c==39))) {
        unsigned total = q==18 ? 160573 : 10447;
        if (argc==3 || (std::string_view(argv[3])=="--range" &&
            parse(argv[4],begin) && parse(argv[5],end) && begin<end && end<=total))
            return q==18 ? run<18,34>(begin,end ? end : total,total)
                         : run<19,39>(begin,end ? end : total,total);
    }
    std::cerr << "usage: priority99 {18 34|19 39} [--range begin end | --extreme | --remaining begin end (18/34 only)]\n";
    return 2;
}
