// Recover sorted spoke lists by deleting every minimum root from the
// outputs. Input: core batches "q c count", followed by count graphs,
// terminated by "0 0 0", then a strictly increasing stream of 25-tables.
#define RESTORE_ONLY
#include "replay74.cpp"
#include "number94.hpp"
#include "extreme99.hpp"
#include <map>
#include <set>
#include <string>

static void validate(const Graph& g, int e, int cap) {
    int mass = 0;
    for (unsigned i=0; i<g.size(); ++i) {
        assert(g[i] < (1u<<g.size()) && !(g[i]>>i&1) && size(g[i])<=cap);
        mass += size(g[i]);
        for (Mask m=g[i]; m; m &= m-1) {
            int j=first(m);
            assert((g[j]>>i&1) && !(g[j]&g[i]));
        }
    }
    assert(mass==2*e);
}

struct Branch {
    std::map<Graph,unsigned> indices;
    std::set<unsigned> used;
    Word roots=0, lists=0, tables=0;

    // For the partial 18/34 stream count the ranges separately.
    std::set<unsigned> leaves, extremes;
    // A second count for each of the remaining input intervals.
    std::vector<int> batch;
    std::array<Word,78> byRange{};
    unsigned rest=0;
    Word prefix=0, leaf=0, both=0, covered=0, third=0, common=0, checked=0;
    void add(const Graph& core) {
        if (core.size()==18 && std::any_of(core.begin(),core.end(),
                [](Mask x){ return size(x)==1; })) leaves.insert(indices.size());
        if (core.size()==18 && extreme(core)) extremes.insert(indices.size());
        if (core.size()==18) {
            const unsigned i=indices.size();
            batch.push_back(i<2048 || extremes.count(i) || leaves.count(i) ? -1 : int(rest++/2000));
        }
        Number label{core,{}};
        label.visit({},1);
        bool fresh=indices.emplace(label.best,indices.size()).second;
        assert(fresh);
    }

    // For one output table, identify identical restorations even when
    // several roots or permutations of equal rows give the same list.
    std::set<std::pair<unsigned,Graph>> local;
    void recover(const Graph& g, int v, int c, int e) {
        ++roots;
        int d=size(g[v]), q=24-d;
        Graph column(25,25), core(q);
        unsigned count=0;
        for (int i=0; i<25; ++i)
            if (i!=v && !(g[v]>>i&1)) column[i]=count++;
        assert(count==unsigned(q));
        auto project = [&](Mask m) {
            Mask row=0;
            for (; m; m &= m-1) {
                unsigned x=column[first(m)];
                if (x<25) row |= 1u<<x;
            }
            return row;
        };
        for (int i=0; i<25; ++i)
            if (column[i]<25) core[column[i]]=project(g[i]);
        validate(core,c,6);
        std::vector<std::array<unsigned,25>> orders;
        Number label{core,{},&orders};
        label.visit({},1);
        unsigned index=indices.at(label.best);
        used.insert(index);
        assert(!orders.empty());
        for (const auto& order : orders) {
            Graph rows;
            int t=0;
            Mask positions=0;
            for (int i=0; i<q; ++i) {
                assert(order[i]<unsigned(q));
                positions |= 1u<<order[i];
            }
            assert(positions==(1u<<q)-1);
            for (Mask m=g[v]; m; m &= m-1) {
                Mask row=0;
                for (Mask b=project(g[first(m)]); b; b &= b-1) row |= 1u<<order[first(b)];
                rows.push_back(row);
                t+=size(row);
            }
            assert(t+d+c==e);
            std::sort(rows.begin(),rows.end());
            local.emplace(index,rows);
        }
    }
    void finish(bool partial, bool combined) {
        if (partial) {
            bool found = false;
            for (const auto& item : local) {
                bool a=item.first<2048, b=leaves.count(item.first);
                prefix += a;
                leaf += b;
                both += a && b;
                bool c=combined && extremes.count(item.first);
                third += c;
                common += c && (a || b);
                checked += a || b || c;
                if (batch.at(item.first)>=0) ++byRange.at(batch[item.first]);
                found |= a || b || c;
            }
            covered += found;
        }
        tables += !local.empty();
        lists += local.size();
        local.clear();
    }
};

int main(int argc, char** argv) {
    bool full=argc==3 && std::string(argv[2])=="--full";
    bool combined=full || (argc==3 && std::string(argv[2])=="--combined");
    assert((argc==2 || combined) && (std::string(argv[1])=="67" || std::string(argv[1])=="68"));
    const int e=std::stoi(argv[1]), slope=e==67 ? 6 : 10;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::map<std::pair<int,int>,Branch> branches;
    for (;;) {
        int q,c,k;
        std::cin >> q >> c >> k;
        assert(std::cin);
        if (!q) { assert(!c && !k); break; }
        assert(18<=q && q<=20 && k>0);
        auto& part=branches[{q,c}];
        for (int i=0; i<k; ++i) {
            Graph core(q);
            for (auto& x : core) std::cin >> x;
            assert(std::cin);
            validate(core,c,6);
            part.add(core);
        }
    }
    Graph g(25), last;
    Word tables=0, count=0, ties=0;
    while (std::cin >> std::ws && !std::cin.eof()) {
        for (auto& x : g) std::cin >> x;
        assert(std::cin && last<g);
        last=g;
        validate(g,e,7);
        int cut[25], score[25], low=2*e;
        for (int i=0; i<25; ++i) {
            int d=size(g[i]);
            cut[i]=e;
            for (Mask m=g[i]; m; m &= m-1) cut[i]-=size(g[first(m)]);
            score[i]=2*cut[i]+(2*d-slope)*d;
            low=std::min(low,score[i]);
        }
        int roots=0;
        for (int i=0; i<25; ++i) if (score[i]==low) {
            int q=24-size(g[i]);
            if (e==68) assert((low==78 && q==19 && cut[i]==39) ||
                              (low==80 && ((q==18 && cut[i]==34) || (q==19 && cut[i]==40))));
            branches.at({q,cut[i]}).recover(g,i,cut[i],e);
            ++roots;
        }
        assert(roots);
        ties += roots>1;
        for (auto& entry : branches) entry.second.finish(entry.first==std::make_pair(18,34),combined);
        ++tables;
    }
    for (const auto& [key,b] : branches) {
        std::cout << key.first << '/' << key.second << " inputs " << b.indices.size()
                  << " used " << b.used.size() << " roots " << b.roots
                  << " lists " << b.lists << " tables " << b.tables << '\n';
        if (key==std::make_pair(18,34)) {
            assert((full ? b.covered==116804 : b.covered==tables) && b.leaves.size()==62);
            assert(b.rest==156000 && b.tables==tables);
            std::cout << "prefix " << b.prefix << " leaf " << b.leaf << " both "
                      << b.both << " covered " << b.covered << '\n';
        }
        if (combined && key==std::make_pair(18,34)) {
            assert(b.extremes.size()==2498);
            std::cout << "extreme " << b.third << " common " << b.common
                      << " checked " << b.checked << '\n';
        }
        if (full && key==std::make_pair(18,34)) {
            assert(b.checked==198066);
            for (unsigned i=0; i<b.byRange.size(); ++i)
                std::cout << "remaining " << i*2000 << ' ' << b.byRange[i] << '\n';
        }
        count += b.lists;
    }
    std::cout << "tables " << tables << " tied " << ties << " lists " << count << std::endl;
    assert(std::cout && tables);
}
