// Necessary conditions at (t, s)=(3,41). See linked105.py for the proof.
// The row search is deliberately bounded. Only a completed failure raises a floor.
#ifdef NDEBUG
#error Keep checks enabled
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <compare>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using namespace std;

namespace placement {
constexpr unsigned allmask = (1u<<25)-1;
using Group = array<int,4>;
unsigned g[25];
long long leaves = 0;
int iof(unsigned bit) { return countr_zero(bit); }
using uint = unsigned;
using Word = std::uint64_t;
using Bits = std::array<Word,16>;
struct Clique {
    uint* g;
    uint maxrow[1024];
    int count = 0;
    Bits compatible[1024], at[25]{};
    int words;
    int calls = 0;
    bool has_loop = false;
    // Choose one pivot. A maximal independent set contains either the
    // pivot or a neighbor. Excluded vertices enforce maximality and order.
    void maximal(uint m, uint rest, uint excluded) {
        if (!rest) {
            if (!excluded) {
                assert(count<1024 && popcount(m)<=7);
                maxrow[count++] = m;
            }
            return;
        }
        int i = countr_zero(rest|excluded);
        for (uint opt = rest&(g[i]|(1u<<i)); opt; opt&=opt-1) {
            int v = countr_zero(opt);
            uint bit = 1u<<v;
            rest^=bit;
            maximal(m|bit, rest&~g[v], excluded&~g[v]);
            excluded|=bit;
        }
    }
    bool independent(uint pool, int need) const {
        if (!need) return true;
        while (popcount(pool)>=need) {
            int i = countr_zero(pool);
            pool&=pool-1;
            if (independent(pool&~g[i], need-1)) return true;
        }
        return false;
    }
    uint rest[128];
    uint chosen[7];
    bool check(int target) {
        // A selected group of t rows cannot miss an independent 9-t.
        for (int k = 0; k<target; ++k) {
            assert(k<7);
            for (int sub = (1<<k)-1; sub>=0; --sub) {
                uint sat = rest[sub]&~chosen[k];
                if (popcount(unsigned(sub))>=2 && independent(sat,8-popcount(unsigned(sub)))) return false;
                rest[(1<<k)+sub] = sat;
            }
        }
        return true;
    }
    // A repeated row can pass the pair test only on a surviving
    // diagonal. Keep those tables, and every search exceeding the
    // shared allowance on the six- and seven-row tests. Otherwise
    // discard target-k-1 independent classes and branch on the first
    // remaining member, allowing all those classes in the child.
    bool search(Bits c, int k, int target) {
        if (has_loop) return true;
        if (++calls>4500) return true;
        assert(k<target && target<=7);
        Bits branch = c;
        for (int n = k+1; n<target; ++n) {
            Bits set = branch;
            bool any = false;
            for (int w = words-1; w>=0; --w) while (set[w]) {
                any = true;
                int j = 63-countl_zero(set[w]), i = w*64+j;
                branch[w]&=~(1ull<<j);
                for (int s = 0; s<=w; ++s) set[s]&=~compatible[i][s];
                set[w]&=~(1ull<<j);
            }
            if (!any) return false;
        }
        for (int w = 0; w<words; ++w) for (Word row = branch[w]; row; row&=row-1) {
            int i = w*64+countr_zero(row);
            chosen[k] = maxrow[i];
            if (k+1<target) {
                Bits next{};
                int n = 0;
                for (int j = 0; j<words; ++j) {
                    next[j] = c[j]&compatible[i][j];
                    n+=popcount(next[j]);
                }
                if (n+k+1>=target && search(next, k+1, target)) return true;
            } else if (check(target)) return true;
            c[w]&=~(row&-row);
        }
        return false;
    }
    Bits all{};
    void init(uint* graph) {
        g = graph;
        maximal(0, allmask,0);
        words = (count+63)/64;
        for (int j = 0; j<count; ++j) {
            all[j/64]|=1ull<<(j%64);
            for (uint m = maxrow[j]; m; m&=m-1) at[countr_zero(m)][j/64]|=1ull<<(j%64);
        }
        for (int j = 0; j<count; ++j) compatible[j] = all;
        // Entries of b index all rows missing this independent seven.
        // None of the ordered pairs from b can be chosen together.
        for (int j = 0; j<count; ++j) if (popcount(maxrow[j])==7) {
            Bits b = all;
            for (uint m = maxrow[j]; m; m&=m-1) {
                const Bits& row = at[countr_zero(m)];
                for (int i = 0; i<words; ++i) b[i]&=~row[i];
            }
            for (int w = 0; w<words; ++w) for (Word m = b[w]; m; m&=m-1) {
                Bits& a = compatible[64*w+countr_zero(m)];
                for (int i = 0; i<words; ++i) a[i]&=~b[i];
            }
        }
        for (int i = 0; i<count; ++i) if (compatible[i][i/64]>>(i%64)&1) has_loop = true;
        rest[0] = allmask;
    }
};

int known, examined, tables;
void visit(int n, unsigned cand, unsigned marks, unsigned hits) {
    if (n) {
        for (; cand; cand&=cand-1) {
            unsigned v = g[iof(cand)];
            visit(n-1,(cand&(cand-1))&~v, marks|(cand&-cand), hits|v);
        }
        return;
    }
    ++leaves;
    // The four marks leave three blanks and eighteen other vertices,
    // including at least thirteen private vertices and at most one triple.
    if (popcount(hits)!=18) return;
    unsigned blank = allmask^marks^hits;
    Group groups{}, contacts{}; unsigned priv[4]{};
    vector<unsigned> positive; vector<int> ht;
    int extra = 0;
    for (unsigned m = hits; m; m&=m-1) {
        unsigned to = g[iof(m)];
        int tag = 0, ix = 0;
        for (unsigned b = marks; b; b&=b-1,++ix)
            tag|=((to>>iof(b))&1)<<ix;
        if (popcount(unsigned(tag))==1) {
            int k = iof(tag);
            priv[k]|=m&-m;
            ++groups[k];
            contacts[k]+=popcount(to&blank);
        } else {
            extra+=popcount(unsigned(tag))-2;
            positive.push_back(tag);
            ht.push_back(popcount(to&blank));
        }
    }
    if (extra>1 || positive.size()>5 || *max_element(groups.begin(), groups.end())>4) return;
    // Reuse the same extension test for every placement of this graph.
    if (!known) {
        Clique cl;
        cl.init(g);
        known = cl.search(cl.all,0,6)?6:5;
        if (known==6 && cl.search(cl.all,0,7)) known = 7;
    }
    ++examined;
    int d = 0;
    for (unsigned m = blank; m; m&=m-1) d+=popcount(g[iof(m)]&blank);
    cout << known<<' '<<d/2;
    for (int x:groups) cout<<' '<<x;
    for (int x:contacts) cout<<' '<<x;
    for (int a = 0; a<4; ++a) for (int b = a+1; b<4; ++b) {
        int e = 0;
        for (unsigned m = priv[a]; m; m&=m-1) e+=popcount(g[iof(m)]&priv[b]);
        cout << ' '<<e;
    }
    for (size_t i = 0; i<positive.size(); ++i) cout<<' '<<positive[i]<<' '<<ht[i];
    cout << '\n';
}

void census(int edges) {
    while (cin >> g[0]) {
        for (int i = 1; i<25; ++i) cin >> g[i];
        assert(cin);
        int w = 0;
        for (int i = 0; i<25; ++i) {
            assert(g[i]<=allmask && !(g[i]>>i&1));
            w += popcount(g[i]);
            for (int j = 0; j<i; ++j) {
                assert((g[i]>>j&1)==(g[j]>>i&1));
                if (g[i]>>j&1) assert(!(g[i]&g[j]));
            }
        }
        assert(w==2*edges);
        ++tables;
        known = 0;
        visit(4, allmask,0,0);
    }
    assert(cin.eof());
    cout << "counts " << tables << ' ' << leaves << ' ' << examined << '\n';
}
}

// Every restored pair knows six (private edge, double-to-blank contact)
// counts on its four remaining marks. Keep all tie permutations.
namespace overlap {
using Key = array<int,14>;
using Row = array<int,6>;
using Alternative = array<int,15>;
struct Record {
    array<int,6> edges{}, contacts{};
    int saving, cap, triple = -1;
    auto operator<=>(const Record&) const = default;
};
map<Key,vector<Record>> records;

int at(int i, int j) {
    if (j < i) swap(i,j);
    assert(i<j);
    return i*(7-i)/2+j-i-1;
}

void read(int e) {
    int count;
    cin >> count;
    string line;
    getline(cin,line);
    while (count--) {
        getline(cin,line);
        istringstream in(line);
        int cap, d, groups[4], c[4], edges[6], m, h;
        in >> cap >> d;
        for (int& a : groups) in >> a;
        for (int& a : c) in >> a;
        for (int& a : edges) in >> a;
        assert(in);
        if (cap < 6) continue;
        vector<pair<int,int>> marks;
        while (in >> m >> h) marks.emplace_back(m,h);
        array<int,4> p{0,1,2,3};
        do {
            Key k{};
            Record r;
            k[0] = d;
            bool valid = true;
            for (int i=0; i<4; ++i) {
                k[i+1] = groups[p[i]];
                k[i+5] = c[p[i]];
                valid &= i==0 || k[i]<=k[i+1];
                for (int j=i+1; j<4; ++j) r.edges[at(i,j)] = edges[at(p[i],p[j])];
            }
            if (!valid) continue;
            int j = 9;
            for (auto [tag,amount] : marks) {
                unsigned t = 0;
                for (int i=0; i<4; ++i) t |= ((tag>>p[i])&1)<<i;
                assert(j<14);
                k[j++] = t;
                if (popcount(t)==2)
                    r.contacts[at(countr_zero(t),bit_width(t)-1)] += amount;
                else {
                    assert(popcount(t)==3 && r.triple==-1);
                    r.triple = amount;
                }
            }
            sort(k.begin()+9,k.end());
            r.saving = 68-e;
            r.cap = cap;
            records[k].push_back(r);
        } while (next_permutation(p.begin(),p.end()));
    }
}

struct Window {
    int a, b;
    array<int,6> pair{};
    array<int,25> cost{};
    vector<const Record*> options;
};

bool compatible(const Window& x, const Record& r, const Window& y, const Record& s) {
    // Pair indices increase in both lists.
    int i=0, j=0;
    while (i<6 && j<6) {
        if (x.pair[i]<y.pair[j]) ++i;
        else if (x.pair[i]>y.pair[j]) ++j;
        else {
            if (r.edges[i]!=s.edges[j] || r.contacts[i]!=s.contacts[j]) return false;
            ++i;
            ++j;
        }
    }
    return true;
}

struct Inventory {
    int b, g[6], z[10], length[6], copies[36]{};
    int price[36][25];
    vector<Alternative> output;
    int id(int i,int j) const { return 6*i+j; }

    // §902 or §35. A double with the fewest blank contacts has m <= x/r.
    // Use the same lower price as linked104.cpp on every unassigned pair.
    int lower(int i, int j, int r, int x, int d, const int* c) const {
        int base = max(0,g[i]+g[j]+r-5);
        if (!r) return base;
        int result = 500;
        for (int m=0; m<=x/r; ++m) {
            int value = base;
            if (g[i]==4) value = max(value,2+2*g[j]-c[i]-m);
            if (g[j]==4) value = max(value,2+2*g[i]-c[j]-m);
            constexpr int floor[] = {0,0,0,0,0,1,2,3,4,7,10,15};
            int v = 3-m+g[i]+g[j], inside = min(d,(3-m)*(3-m)/4);
            int ci = c[i]-m*(g[i]==4), cj = c[j]-m*(g[j]==4);
            value = max({value,floor[v]-inside-ci-cj,g[i]*(v-9)-ci,g[j]*(v-9)-cj});
            result = min(result,value);
        }
        return result;
    }

    void scan(Alternative base) {
        int d = base[0], t = base[1];
        const int* c = base.data()+3;
        int C = accumulate(c,c+6,0), h = 24-2*d-t-C, delta = h+2*t-6;
        int maxEdges = (6*(21+b)-C+5*b-t)/2;
        int cap = 3-(d>0);
        assert(h>=0 && h<=24 && delta>=0);
        Row A{};
        for (int a=0; a<6; ++a) {
            A[a] = 53-8*length[a]-2*g[a];
            for (int i=0; i<10-b; ++i)
                if (z[i]>>a&1) A[a] += popcount(unsigned(z[i]))-1;
        }
        for (int i=0; i<6; ++i) for (int j=i+1; j<6; ++j) {
            int w = id(i,j), r = copies[w];
            for (int x=0; x<=min(h,cap*r); ++x) price[w][x] = lower(i,j,r,x,d,c);
        }
        int gain = 0;
        vector<Window> options;
        for (int i=0; i<6; ++i) for (int j=i+1; j<6; ++j) {
            int n = 38-length[i]-length[j];
            for (int k=0; k<10-b; ++k) n += (z[k]>>i&1) && (z[k]>>j&1);
            assert(22<=n && n<=28);
            int first = min(length[i],length[j]);
            int ff[] = {4,2,2,3,2*(first==6)-(first==8),1,1};
            int f = ff[n-22];
            gain += f;
            A[i] += f;
            A[j] += f;
            if (n!=25) continue;
            assert(first==6 || first==7);

            Key key{};
            key[0] = d;
            int mark[4], l = 0;
            for (int a=0; a<6; ++a) if (i!=a && j!=a) {
                mark[l] = a;
                key[1+l] = g[a];
                key[5+l] = c[a];
                ++l;
            }
            int pos = 9;
            for (int k=0; k<10-b; ++k) if (!(z[k]>>i&1) && !(z[k]>>j&1)) {
                int tag = 0;
                for (int a=0; a<4; ++a) tag |= (z[k]>>mark[a]&1)<<a;
                assert(pos<14);
                key[pos++] = tag;
            }
            sort(key.begin()+9,key.end());
            auto it = records.find(key);
            if (it==records.end()) continue;

            Window p;
            p.a=i;
            p.b=j;
            for (int a=0; a<4; ++a) for (int k=a+1; k<4; ++k)
                p.pair[at(a,k)] = id(mark[a],mark[k]);
            // Price the eight crossing pairs, retaining h on those pairs.
            // Leave the omitted pair itself for the interval test below.
            auto& cost = p.cost;
            fill(cost.begin()+1,cost.begin()+h+1,500);
            for (int a=0; a<6; ++a) for (int k=a+1; k<6; ++k)
                if ((a==i || a==j) != (k==i || k==j)) {
                    int w = id(a,k);
                    for (int u=h; u>=0; --u) {
                        int best = 500;
                        for (int x=0; x<=min(u,cap*copies[w]); ++x)
                            best = min(best,cost[u-x]+price[w][x]);
                        cost[u] = best;
                    }
                }
            for (const Record& r : it->second) {
                if (r.cap<13-first || r.saving>2-(first==6)) continue;
                if (r.triple>=0 && r.triple!=t) continue;
                p.options.push_back(&r);
            }
            if (!p.options.empty()) options.push_back(move(p));
        }

        // Pretend every order-25 pair costs 68, then restore the largest
        // available savings on each. A proposed record must coexist with
        // enough compatible records to bring the bound on H down to 11.
        int high = gain-27+2*b+6+delta-d;
        bool changed;
        do {
            changed = false;
            for (Window& p : options) {
                auto reject = [&](const Record* r) {
                    int remaining = high-11-r->saving;
                    for (const Window& q : options) if (&p!=&q) {
                        for (const Record* s : q.options) if (compatible(p,*r,q,*s)) {
                            remaining -= s->saving;
                            break;
                        }
                    }
                    if (remaining>0) return true;
                    int H = max(base[2],remaining+11);
                    int i = p.a, j = p.b, w = id(i,j);
                    int left = h-accumulate(r->contacts.begin(),r->contacts.end(),0);
                    int fixed = accumulate(r->edges.begin(),r->edges.end(),0);
                    int K = fixed+6*(g[i]+g[j])-c[i]-c[j];
                    // Eliminate the cross-edge count using the private
                    // degree sums. The terms in the triple degree cancel.
                    int lo = K-65-4*b-d+t+H;
                    int hi = min(13-r->saving,K-43-2*b-d-delta-H);
                    for (int x=0; x<=min(left,cap*copies[w]); ++x) {
                        int need = max(lo,price[w][x]);
                        if (need<=hi && need+fixed+p.cost[left-x]<=maxEdges) return false;
                    }
                    return true;
                };
                changed |= erase_if(p.options,reject)>0;
            }
        } while (changed);
        for (const Window& p : options) if (!p.options.empty()) {
            int saving = p.options.front()->saving;
            high -= saving;
            A[p.a] -= saving;
            A[p.b] -= saving;
        }
        if (high>11) return;
        assert(high>=base[2]);
        for (int i=0; i<6; ++i) assert(A[i]>=base[9+i]);
        base[2] = high;
        copy(A.begin(),A.end(),base.begin()+9);
        output.push_back(base);
    }

    void run(int count) {
        for (int a=0; a<6; ++a) {
            cin >> g[a];
            length[a]=g[a];
        }
        for (int k=0; k<10-b; ++k) {
            cin >> z[k];
            for (int a=0; a<6; ++a) length[a] += z[k]>>a&1;
            unsigned m = z[k];
            if (popcount(m)==2) ++copies[id(countr_zero(m),bit_width(m)-1)];
        }
        for (int k=0; k<count; ++k) {
            Alternative alt;
            for (int& x : alt) cin >> x;
            assert(cin);
            scan(alt);
        }
        cout << output.size();
        for (int a : g) cout << ' ' << a;
        for (int k=0; k<10-b; ++k) cout << ' ' << z[k];
        cout << '\n';
        for (const auto& alt : output) {
            for (int x : alt) cout << x << ' ';
            cout << '\n';
        }
    }
};

void search(int p) {
    read(66);
    read(67);
    for (auto& [key,images] : records) {
        sort(images.begin(),images.end());
        images.erase(unique(images.begin(),images.end()),images.end());
        sort(images.begin(),images.end(),[](const Record& a,const Record& b) {
            return a.saving>b.saving;
        });
    }
    int count;
    while (cin >> count) {
        Inventory s;
        s.b=p-21;
        s.run(count);
    }
    assert(cin.eof());
}
}

int main(int argc, char* argv[]) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    assert(argc==2);
    int task = stoi(argv[1]);
    if (task==66 || task==67) {
        placement::census(task);
    } else {
        assert(task==21 || task==22);
        overlap::search(task);
    }
}
