#pragma once
// Independent three-terminal tensor construction for the 14-bundle wheel test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace wheel {
using namespace std;
constexpr int D = 465;
using Row = vector<pair<int,int>>; // strictly increasing (coordinate, positive count)
using Map = array<Row,D>;          // columns
using Perm = array<int,D>;

inline void require(bool ok, const string& why) {
    if (!ok) throw runtime_error(why);
}

// A partition is stored redundantly, as the bitset of companions of each point.
using Blocks = array<int,4>;
struct Diagram {
    Blocks u{1,2,4,8}, o{1,2,4,8}, mark{};
    int odd = 0;
    auto operator<=>(const Diagram&) const = default;

    static void unite(Blocks& b, int i, int j) {
        int c = b[i] | b[j];
        for (int k=0; k<4; ++k) if (c>>k & 1) b[k] = c;
    }
    bool consistent() {
        for (int i=0; i<4; ++i) {
            for (int k=0; k<4; ++k) if (u[i]>>k & 1) mark[i] |= mark[k];
            if (mark[i]==3) return false;
        }
        return true;
    }
    Diagram restrict_to(array<int,3> ids) const {
        Diagram r;
        for (int i=0; i<3; ++i) {
            int x = ids[i];
            r.mark[i] = mark[x];
            r.odd |= ((odd>>x)&1)<<i;
            for (int j=0; j<i; ++j) {
                if (u[x]==u[ids[j]]) unite(r.u,i,j);
                if (o[x]==o[ids[j]]) unite(r.o,i,j);
            }
        }
        return r;
    }
    int forget_weight(int i) const {
        if (odd>>i & 1) return 0;
        return (u[i]==(1<<i) ? 2 : 1) * (o[i]==(1<<i) ? 2 : 1);
    }
};

// Build partitions in lexicographic restricted-growth order by inserting points.
inline vector<Blocks> partitions() {
    vector<Blocks> p;
    for (int s=0; s<=1; ++s) for (int t=0; t<=s+1; ++t) {
        Blocks b{1,2,4,8};
        if (s==0) Diagram::unite(b,0,1);
        if (t<=s) Diagram::unite(b,t,2);
        p.push_back(b);
    }
    return p;
}
inline vector<Diagram> states() {
    vector<Diagram> result;
    auto part = partitions();
    for (auto u : part) {
        for (int m=0; m<27; ++m) {
            Diagram d;
            d.u = u;
            d.mark = {m/9, m/3%3, m%3, 0};
            auto original = d.mark;
            if (!d.consistent() || d.mark!=original) continue;
            for (int h=0; h<2; ++h) for (int s=0; s<2; ++s) for (int t=0; t<2; ++t) {
                d.odd = h+2*s+4*t;
                bool valid = true;
                for (int block : u) if (__builtin_parity(d.odd & block)) valid=false;
                if (valid) for (auto o : part) {
                    d.o = o;
                    result.push_back(d);
                }
            }
        }
    }
    require(result.size()==D,"state census");
    return result;
}

struct Term {
    bool u, o, odd;
    int mark;
    bool attach(Diagram& d, int i, int j) const {
        if (u) Diagram::unite(d.u,i,j);
        if (o) Diagram::unite(d.o,i,j);
        if (odd) d.odd ^= (1<<i) ^ (1<<j);
        d.mark[i] |= mark;
        return d.consistent();
    }
};
using Link = vector<Term>; // repeated terms give the integer multiplicities
inline Link link(const string& word) {
    if (word=="U") return {{true,true,false,0},{true,true,true,0}};
    if (word=="WA" || word=="WB") {
        int m = word=="WA" ? 1 : 2;
        return {{false,true,false,0},{true,true,true,0},
                {true,false,true,m},{true,true,false,m}};
    }
    Link out;
    for (unsigned subset=0; subset<(1u<<word.size()); ++subset) {
        int m=0;
        for (unsigned i=0; i<word.size(); ++i) if (subset>>i & 1) {
            switch (word[i]) {
                case 'N': break;
                case 'X': m |= 3; break;
                case 'A': m |= 1; break;
                case 'B': m |= 2; break;
                default: throw runtime_error("unknown path");
            }
        }
        if (m!=3) out.push_back({subset!=0, subset+1!=(1u<<word.size()),
                                 bool(__builtin_parity(subset)),m});
    }
    return out;
}

inline Row collect(const map<int,int>& a) { return Row(a.begin(),a.end()); }
inline Row apply_map(const Map& a, const Row& x, bool primitive=true) {
    int64_t totals[D]{};
    Row out;
    for (auto [i,v] : x) for (auto [j,w] : a[i]) {
        if (!totals[j]) out.emplace_back(j,0);
        totals[j] += int64_t(v)*w;
    }
    int64_t g=primitive ? 0 : 1;
    if (primitive) for (auto [i,v] : out) g=gcd(g,totals[i]);
    for (auto& [i,v] : out) {
        if (totals[i]/g > INT32_MAX) throw overflow_error("row");
        v=int(totals[i]/g);
    }
    sort(out.begin(),out.end());
    return out;
}
inline Row permute(Row x, const Perm& p) {
    for (auto& [i,v] : x) i=p[i];
    sort(x.begin(),x.end());
    return x;
}

// Two-terminal f0, assuming the remaining source parities agree.
inline int score(const Diagram& d, int a, int b) {
    bool joined = d.o[a]==d.o[b];
    if (d.u[a]!=d.u[b]) return joined ? 2 : 0;
    if (d.odd>>a & 1) return joined ? -1 : -2;
    return joined ? 1 : 0;
}
inline int pair_weight(Diagram x, const Diagram& y) {
    x.odd ^= y.odd;
    for (int i=0; i<3; ++i) {
        x.mark[i] |= y.mark[i];
        for (int j=0; j<i; ++j) {
            if (y.u[i]==y.u[j]) Diagram::unite(x.u,i,j);
            if (y.o[i]==y.o[j]) Diagram::unite(x.o,i,j);
        }
    }
    return x.consistent() ? x.forget_weight(0)*score(x,1,2) : 0;
}

struct System {
    vector<Diagram> basis=states();
    map<Diagram,int> index;
    array<Perm,4> action;
    vector<Map> steps;
    vector<Row> seeds;
    array<array<int,D>,D> W;
    array<int,D> hub;

    Map transfer(const Link& l, int i, int j) const {
        Map result;
        for (int k=0; k<D; ++k) {
            map<int,int> col;
            for (Term term : l) {
                Diagram d=basis[k];
                if (!term.attach(d,i,j)) continue;
                if (j!=3) ++col[index.at(d)];
                else if (int w=d.forget_weight(2)) col[index.at(d.restrict_to({0,1,3}))]+=w;
            }
            result[k]=collect(col);
        }
        return result;
    }
    Row seed(const Link& l) const {
        map<int,int> x;
        for (Term t : l) {
            Diagram d;
            if (t.attach(d,1,2)) ++x[index.at(d)];
        }
        return collect(x);
    }
    System() {
        for (int i=0; i<D; ++i) index.emplace(basis[i],i);
        require(index.size()==D,"non-distinct states");
        for (int i=0; i<D; ++i) {
            auto d=basis[i];
            for (int g=0; g<4; ++g) {
                Diagram v=(g&1) ? d.restrict_to({0,2,1}) : d;
                if (g&2) for (int& m : v.mark) if (m) m=3-m;
                action[g][i]=index.at(v);
            }
            for (int j=0; j<D; ++j) W[i][j]=pair_weight(d,basis[j]);
            hub[i]=0;
            for (Term u : link("U")) {
                auto v=d;
                if (u.attach(v,1,2)) hub[i]+=v.forget_weight(2)*score(v,0,1);
            }
        }
        for (auto& p : action) for (int i=0; i<D; ++i) {
            require(p[p[i]]==i && hub[i]==hub[p[i]],"hub symmetry");
            for (int j=0; j<D; ++j)
                if (W[i][j]!=W[p[i]][p[j]] || W[i][j]!=W[j][i])
                    throw runtime_error("bilinear symmetry");
        }
        for (auto w : {"N","X","A","B","U"}) steps.push_back(transfer(link(w),0,2));
        for (int i : {2,0}) for (int m : {1,2})
            steps.push_back(transfer({{false,false,false,m}},i,i));
        for (auto w : {"","N","X","U","WA","WB","AX","BX","ABX","AA","BB"}) {
            seeds.push_back(seed(link(w)));
            steps.push_back(transfer(link(w),2,3));
        }
        check_lifts();
    }

    // Raw counts, including every column before gcd reduction.
    void check_lifts() const {
        const Map &n=steps[10], &u=steps[12];
        for (int side=0; side<2; ++side) {
            string a=side ? "B" : "A";
            const Map &mark=steps[5+side], &w=steps[13+side];
            const Map aa=transfer(link("N"+a+a),2,3), na=transfer(link("NN"+a),2,3);
            const Map single=transfer(link(a),2,3);
            for (int i=-1; i<D; ++i) {
                auto image=[&](const Map& op, string word) {
                    return i<0 ? seed(link(word)) : op[i];
                };
                auto add=[](Row x, const Row& y) {
                    map<int,int> r(x.begin(),x.end());
                    for (auto [k,v] : y) r[k]+=v;
                    return collect(r);
                };
                Row plain=image(u,"U"), marked=apply_map(mark,plain,false);
                Row common=add(marked,image(w,"W"+a));
                require(image(aa,"N"+a+a)==add(common,marked),"Naa lift");
                require(image(na,"NN"+a)==add(common,plain),"NNa lift");
                Row path=image(single,a);
                Row subdiv=apply_map(n,apply_map(mark,image(n,"N"),false),false);
                require(subdiv==add(path,path),"N-mark-N subdivision");
            }
        }
    }
    Row canon(const Row& x) const {
        Row best=x;
        for (int g=1; g<4; ++g) best=min(best,permute(x,action[g]));
        return best;
    }
    vector<Row> orbit(const Row& x) const {
        vector<Row> b{x};
        for (int g=1; g<4; ++g) {
            Row y=permute(x,action[g]);
            if (find(b.begin(),b.end(),y)==b.end()) b.push_back(move(y));
        }
        return b;
    }
};
} // namespace wheel
