// Recover actual slot permutations in the source numbering, including
// repeated spokes and ties. Each branch prints one line per input in
// order, even for inputs with no minimum list. The five successes at
// 25/67 use the Lean layout numberings, supplied on standard input.
#define RESTORE_ONLY
#include "replay74.cpp"
#include "number94.hpp"
#include <fstream>
#include <iomanip>
#include <map>
#include <set>
#include <tuple>

using Order = std::array<unsigned,25>;
using Rows = std::array<Mask,6>;
using Code = __uint128_t;
using Key = std::pair<int,int>;

Graph read(std::istream& in, int n, int e, int cap) {
    Graph g(n);
    int mass = 0;
    for (int i=0; i<n; ++i) {
        in >> g[i];
        assert(in && g[i] < (1u<<n) && size(g[i])<=cap && !(g[i]>>i&1));
        mass += size(g[i]);
        for (int j=0; j<i; ++j) {
            assert((g[i]>>j&1)==(g[j]>>i&1));
            if (g[i]>>j&1) assert(!(g[i]&g[j]));
        }
    }
    assert(mass==2*e);
    return g;
}

struct Entry {
    Rows rows;
    unsigned id;
    Code code;
    bool operator<(const Entry& b) const {
        return std::tie(rows,id,code)<std::tie(b.rows,b.id,b.code);
    }
};

struct Input {
    Graph core;
    Order inverse{};
    std::vector<Entry> entries;

    // Reconstruct the adjacency of every source slot, then check the
    // packed inverse against each target neighborhood, including zeros.
    void check(const Entry& hit, const Graph& target, int d) const {
        int n = target.size(), q = core.size();
        assert(q+d+1==n && !(hit.code>>(5*n)));
        Mask source[25]{};
        std::copy(core.begin(),core.end(),source);
        for (int j=0; j<d; ++j) {
            source[q+j] = hit.rows[j] | (1u<<(n-1));
            source[n-1] |= 1u<<(q+j);
            for (Mask m=hit.rows[j]; m; m &= m-1) source[first(m)] |= 1u<<(q+j);
        }
        Mask used = 0;
        for (int i=0; i<n; ++i) {
            int x = (hit.code>>(5*i))&31;
            assert(x<n);
            used |= 1u<<x;
            Mask actual=0;
            for (Mask m=target[i]; m; m &= m-1) actual |= 1u<<((hit.code>>(5*first(m)))&31);
            assert(actual==source[x]);
        }
        assert(used==(1u<<n)-1);
    }
};

struct Branch {
    std::map<Graph,unsigned> ids;
    std::vector<Input> data;
    unsigned roots=0;

    void add(Graph g) {
        std::vector<Order> maps;
        Number label{g,{},&maps};
        label.visit({},1);
        assert(!maps.empty());
        bool fresh=ids.emplace(label.best,data.size()).second;
        assert(fresh);
        Input x{std::move(g),{},{}};
        for (unsigned i=0; i<x.core.size(); ++i) x.inverse.at(maps[0][i])=i;
        data.push_back(std::move(x));
    }

    void recover(const Graph& g, int v, unsigned id) {
        ++roots;
        int n=g.size(), d=size(g[v]), q=n-1-d;
        assert(1<=d && d<=6);
        Graph core(q);
        Order col{};
        int pos=0;
        for (int i=0; i<n; ++i)
            if (i!=v && !(g[v]>>i&1)) col[i]=pos++;
        assert(pos==q);
        for (int i=0; i<n; ++i)
            if (i!=v && !(g[v]>>i&1))
                for (Mask s=g[i]&~g[v]; s; s &= s-1) core[col[i]] |= 1u<<col[first(s)];
        std::vector<Order> maps;
        Number label{core,{},&maps};
        label.visit({},1);
        Input& x=data.at(ids.at(label.best));
        assert(!maps.empty());
        for (const auto& order : maps) {
            Order slot{};
            for (int i=0; i<n; ++i)
                if (i!=v && !(g[v]>>i&1)) slot[i]=x.inverse[order[col[i]]];
            std::vector<std::tuple<int,Mask,int>> spokes;
            for (Mask s=g[v]; s; s &= s-1) {
                int i=first(s);
                Mask a=0;
                for (Mask m=g[i]^(1u<<v); m; m &= m-1) a |= 1u<<slot[first(m)];
                spokes.emplace_back(size(a),a,i);
            }
            std::sort(spokes.begin(),spokes.end());
            Entry hit{{},id,0};
            slot[v]=n-1;
            for (int j=0; j<d; ++j) {
                hit.rows[j]=std::get<1>(spokes[j]);
                slot[std::get<2>(spokes[j])]=q+j;
            }
            for (int i=0; i<n; ++i) hit.code |= Code(slot[i])<<(5*i);
            x.check(hit,g,d);
            x.entries.push_back(hit);
        }
    }

    Word emit(const Key& key) {
        Word count=0, used=0;
        for (unsigned i=0; i<data.size(); ++i) {
            auto& a=data[i].entries;
            std::sort(a.begin(),a.end());
            std::cout << key.first << ' ' << key.second << ' ' << i;
            used += !a.empty();
            for (unsigned j=0; j<a.size(); ++j) {
                const auto& z=a[j];
                if (j && z.rows==a[j-1].rows) {
                    assert(z.id==a[j-1].id);
                    continue;
                }
                ++count;
                std::cout << ' ' << z.rows[0] << ' ' << z.rows[1] << ' ' << z.id
                          << ' ' << std::hex << Word(z.code>>64) << std::setfill('0')
                          << std::setw(16) << Word(z.code) << std::dec;
            }
            std::cout << '\n';
        }
        std::cerr << key.first << '/' << key.second << " inputs " << data.size()
                  << " used " << used << " roots " << roots << " codes " << count << '\n';
        return count;
    }
};

int main(int argc,char** argv) {
    const bool ties=argc==7 && std::string(argv[6])=="--ties";
    if ((!ties && argc!=6) || (std::string(argv[1])!="19" && std::string(argv[1])!="25")) {
        std::cerr << "usage: maps100 19|25 67.in 14.g 1940.cores 67.g [--ties] <layouts\n";
        return 2;
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const int n=std::stoi(argv[1]);
    int e=0,k=0,a=0;
    std::ifstream in(argv[2]);
    std::map<Key,Branch> branches;
    for (int m : {14,19,25}) {
        int width,parts;
        in >> width >> e >> k >> a >> parts;
        assert(in && width==m);
        while (parts--) {
            int q,c,num;
            in >> q >> c >> num;
            assert(in && q<m && num!=0);
            std::ifstream intermediate;
            if (num<0) {
                assert(num==-1 && (q==14 || q==19));
                intermediate.open(argv[q==14 ? 3 : 4]);
                num = q==14 ? 1588 : 172534;
            }
            for (int i=0; i<num; ++i) {
                auto g=read(intermediate.is_open() ? intermediate : in,q,c,k);
                if (n==m) branches[{q,c}].add(std::move(g));
            }
            if (intermediate.is_open()) assert((intermediate>>std::ws).eof());
        }
        if (n==m) break;
    }
    std::map<unsigned,Graph> layouts;
    if (n==25) {
        for (int j=0; j<5; ++j) {
            unsigned id;
            std::cin >> id;
            layouts.emplace(id,read(std::cin,n,e,k+1));
        }
        assert(layouts.size()==5 && (std::cin>>std::ws).eof());
    }
    std::ifstream source(argv[n==19 ? 4 : 5]);
    unsigned total=n==19 ? 172534 : 613285;
    for (unsigned id=0; id<total; ++id) {
        Graph g=read(source,n,e,k+1);
        if (layouts.count(id)) {
            auto& t=layouts.at(id);
            Number u{g,{}}, v{t,{}};
            u.visit({},1); v.visit({},1);
            assert(u.best==v.best);
            g=t;
            layouts.erase(id);
        }
        int low=2*e;
        Order cut{},score{};
        for (int i=0; i<n; ++i) {
            int d=size(g[i]), c=e;
            for (Mask s=g[i]; s; s &= s-1) c-=size(g[first(s)]);
            cut[i]=c;
            low=std::min(low,2*c+(2*d-a)*d);
            score[i]=2*c+(2*d-a)*d;
        }
        // The second comparison of RamseyTie105, made only at the
        // original minima. Recover every tied slot, including automorphisms.
        Order cost{};
        unsigned cheapest=~0u;
        for (int i=0; i<n; ++i) if (int(score[i])==low) {
            int d=size(g[i]);
            assert(branches.count({n-1-d,cut[i]}));
            if (ties) {
                cost[i]=(d==(n+1)/5 ? 0 : d+1)*4194304;
                for (Mask s=g[i]; s; s &= s-1) {
                    int j=first(s);
                    unsigned w=64*size(g[j])+e-cut[j];
                    cost[i]+=w*w;
                }
            }
            cheapest=std::min(cheapest,cost[i]);
        }
        int minima=0;
        for (int i=0; i<n; ++i) if (int(score[i])==low && cost[i]==cheapest) {
            branches.at({n-1-size(g[i]),cut[i]}).recover(g,i,id);
            ++minima;
        }
        assert(minima);
    }
    assert(layouts.empty() && (source>>std::ws).eof());
    Word codes=0;
    for (auto& [key,b] : branches) codes+=b.emit(key);
    std::cerr << "targets " << total << " codes " << codes << std::endl;
    std::cout.flush();
    assert(std::cout && codes==(ties ? (n==19 ? 605969 : 829272) : (n==19 ? 964629 : 1781901)));
}
