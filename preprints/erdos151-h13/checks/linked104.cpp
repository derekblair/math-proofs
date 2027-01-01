// External three-blank test after §889. See linked104.py for both input formats.
// Use C++20 with assertions. This is separate from the Lean hypotheses.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;

namespace {
constexpr unsigned full = (1u << 25) - 1;
constexpr int inf = 500;

void census(int edges) {
    // At each step only greater vertices missing all earlier marks remain.
    // A union of 18 neighbors leaves exactly three blanks.
    int tables = 0, triples = 0, records = 0;
    long long quadruples = 0;
    unsigned g[25];
    while (cin >> g[0]) {
        for (int i = 1; i < 25; ++i) {
            cin >> g[i];
            assert(cin);
        }
        int mass = 0;
        for (int i = 0; i < 25; ++i) {
            assert(g[i] <= full && !(g[i] >> i & 1));
            mass += popcount(g[i]);
            for (int j = 0; j < i; ++j) {
                assert((g[i] >> j & 1) == (g[j] >> i & 1));
                if (g[i] >> j & 1) assert(!(g[i] & g[j]));
            }
        }
        assert(mass == 2*edges);
        ++tables;
        for (unsigned aa = full; aa; aa &= aa-1) {
            int a = countr_zero(aa);
            for (unsigned bb = (aa & (aa-1)) & ~g[a]; bb; bb &= bb-1) {
                int b = countr_zero(bb);
                unsigned ab = g[a] | g[b];
                for (unsigned cc = (bb & (bb-1)) & ~ab; cc; cc &= cc-1) {
                    int c = countr_zero(cc);
                    unsigned abc = ab | g[c];
                    for (unsigned dd = (cc & (cc-1)) & ~abc; dd; dd &= dd-1) {
                        int d = countr_zero(dd);
                        ++quadruples;
                        unsigned used = abc | g[d];
                        if (popcount(used) != 18) continue;
                        ++triples;
                        unsigned blanks = full ^ used ^ (1u<<a) ^ (1u<<b) ^ (1u<<c) ^ (1u<<d);
                        int massD = 0, extra = 0;
                        for (unsigned m = blanks; m; m &= m-1)
                            massD += popcount(g[countr_zero(m)] & blanks);
                        array<int,4> groups{}, contacts{};
                        vector<unsigned> labels;
                        for (unsigned m = used; m; m &= m-1) {
                            unsigned row = g[countr_zero(m)];
                            unsigned tag = (row>>a & 1) + 2*(row>>b & 1)
                                         + 4*(row>>c & 1) + 8*(row>>d & 1);
                            assert(tag);
                            if (popcount(tag) == 1) {
                                ++groups[countr_zero(tag)];
                                contacts[countr_zero(tag)] += popcount(row & blanks);
                            } else {
                                labels.push_back(tag);
                                extra += popcount(tag)-2;
                            }
                        }
                        // At least p-8 >= 13 private vertices remain, at most
                        // four in each group. Only one triple is possible.
                        if (labels.size() > 5 || *max_element(groups.begin(), groups.end()) > 4
                            || extra > 1) continue;
                        ++records;
                        cout << massD/2;
                        for (int x : groups) cout << ' ' << x;
                        for (int x : contacts) cout << ' ' << x;
                        for (unsigned tag : labels) cout << ' ' << tag;
                        cout << '\n';
                    }
                }
            }
        }
    }
    assert(cin.eof());
    cout << "counts " << tables << ' ' << quadruples << ' ' << triples << ' ' << records << '\n';
}

// A single allocation of the h double-to-blank contacts for all six rows.
struct Joint {
    struct Pair {
        int i, j, limit, price[25]{};
    } pairs[15]{};
    int count = 0, h, base[6], target[6], hits[6], cap[6];
    int later[16][6]{}, suffix[16][25]{};

    void finish(int total, int t, int triple, const int g[], const int c[], const int A[]) {
        h = total;
        for (int a = 0; a < 6; ++a) {
            base[a] = 6*g[a]-c[a];
            hits[a] = c[a]+t*(triple>>a & 1);
            target[a] = A[a]+hits[a]-3;
            cap[a] = triple && !(triple>>a & 1) ? g[a] : 0;
        }
        // Cheapest remaining private edges, and a cap on the remaining
        // number of blank contacts in each row.
        fill(suffix[count]+1,suffix[count]+h+1,inf);
        for (int k = count-1; k >= 0; --k) {
            const Pair& p = pairs[k];
            for (int a = 0; a < 6; ++a)
                later[k][a] = later[k+1][a]+((a==p.i || a==p.j) ? p.limit : 0);
            for (int u = 0; u <= h; ++u) {
                int best = inf;
                for (int x = 0; x <= min(u,p.limit); ++x)
                    best = min(best,suffix[k+1][u-x]+p.price[x]);
                suffix[k][u] = best;
            }
        }
    }

    struct Test {
        int W, R, V, delta, lower[6], upper[6], fixed[6];
        int missing[6], row[6]{}, residual[6];
    };

    bool allocate(Test& d, int k, int remaining, int edges) const {
        if (suffix[k][remaining] > edges) return false;
        if (k == count) {
            // edges is the surplus S of private edges over the prices.
            int low = 0, high = 0, vmin = 0, vmax = 0, needed = 0;
            for (int a = 0; a < 6; ++a) {
                int U = d.residual[a], T = d.fixed[a]+d.row[a];
                // U+v_a-S <= e_a <= U+v_a and T <= e_a <= T+R.
                int l = max({0,T,U-edges}), u = min(T+d.R,U+cap[a]);
                if (l > u) return false;
                low += l;
                high += u;
                vmin += max(0,l-U);
                vmax += min(cap[a],u+edges-U);
                needed += max(l,d.missing[a]);
            }
            return low <= d.W && d.W <= high && needed <= d.W+d.delta
                && vmin <= d.V && d.V <= vmax;
        }
        const Pair& p = pairs[k];
        int i = p.i, j = p.j;
        int lo = max({0, d.lower[i]-d.row[i]-later[k+1][i],
                        d.lower[j]-d.row[j]-later[k+1][j]});
        int hi = min({remaining,p.limit,d.upper[i]-d.row[i],d.upper[j]-d.row[j]});
        for (int x = lo; x <= hi; ++x) {
            d.row[i] += x;
            d.row[j] += x;
            d.residual[i] -= p.price[x];
            d.residual[j] -= p.price[x];
            if (allocate(d,k+1,remaining-x,edges-p.price[x])) return true;
            d.row[i] -= x;
            d.row[j] -= x;
            d.residual[i] += p.price[x];
            d.residual[j] += p.price[x];
        }
        return false;
    }

    bool check(int W, int R, int V, int delta, const int load[], const int missed[]) const {
        Test d{};
        d.W = W;
        d.R = R;
        d.V = V;
        d.delta = delta;
        int twice = accumulate(base,base+6,0)+V-W;
        assert(twice%2 == 0);
        for (int a = 0; a < 6; ++a) {
            d.residual[a] = base[a];
            d.missing[a] = missed[a];
            d.fixed[a] = target[a]-load[a];
            // Each row meets each blank. Also 0 <= e_a <= W and
            // 0 <= e_a - (fixed[a]+row[a]) <= R.
            d.lower[a] = max({0,3-hits[a],-d.fixed[a]-R});
            d.upper[a] = min(h,W-d.fixed[a]);
            if (d.lower[a] > d.upper[a] || d.lower[a] > later[0][a]) return false;
        }
        return allocate(d,0,h,twice/2);
    }
};

// One relaxation per choice of blank edges d, blank contacts c of the
// private groups and blank contacts t of the triple. B excludes blank excess.
struct Bound {
    Joint joint;
    int B, delta, minH, t, cap;
    int row[6], partner[6];
};

struct Inventory {
    bool preliminary = false;
    int n, b, g[6], label[10], q[10], length[6], six = 0;
    int order[10], fixedAt[6]{}, load[6]{};
    unsigned later[10]{}, adj[10]{};

    // r doubles on pair ij. If they have x blank contacts in all, one
    // has at most x/r. Return a lower bound on edges between P_i and P_j.
    int price(int i, int j, int r, int x, int d, const int c[]) const {
        int base = max(0, g[i]+g[j]+r-5);
        if (!r) return base;
        int least = inf;
        for (int m = 0; m <= x/r; ++m) {
            int value = base;
            if (g[i] == 4) value = max(value, 2+2*g[j]-c[i]-m); // §66
            if (g[j] == 4) value = max(value, 2+2*g[i]-c[j]-m);
            // Delete m blank neighbors of the double. The graph on the
            // surviving blanks and both groups has independence cap four.
            constexpr int floor[] = {0,0,0,0,0,1,2,3,4,7,10,15};
            int v = 3-m+g[i]+g[j], inside = min(d, (3-m)*(3-m)/4);
            int ci = c[i]-m*(g[i] == 4), cj = c[j]-m*(g[j] == 4);
            value = max({value, floor[v]-inside-ci-cj, g[i]*(v-9)-ci, g[j]*(v-9)-cj});
            least = min(least, value);
        }
        return least;
    }

    bool prepare(Bound& s) const {
        int d, c[6], A[6];
        cin >> d >> s.t >> s.minH;
        for (int& x : c) cin >> x;
        for (int& x : A) cin >> x;
        int C = accumulate(c,c+6,0), h = 24-2*d-C-s.t;
        assert(cin && 0 <= d && d <= 2 && 0 <= h && h <= 24);
        s.delta = h+2*s.t-6;
        s.B = 22-4*b-s.delta;
        assert(s.delta >= 0 && s.B >= 10);

        // Minimum sum of prices with exactly u blank contacts on doubles.
        // Row 6 uses every pair. Each other row only uses incident pairs.
        int dp[7][25]{};
        for (auto& row : dp) fill(row+1,row+h+1,inf);
        for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j) {
            int r = count(label,label+n,(1<<i)+(1<<j));
            int limit = min(h, (3-(d>0))*r);
            int prices[25];
            for (int x = 0; x <= limit; ++x) prices[x] = price(i,j,r,x,d,c);
            auto& pair = s.joint.pairs[s.joint.count++];
            pair.i = i;
            pair.j = j;
            pair.limit = limit;
            copy(prices,prices+limit+1,pair.price);
            for (int a : {i,j,6}) for (int u = h; u >= 0; --u) {
                int best = inf;
                for (int x = 0; x <= min(u,limit); ++x)
                    best = min(best, dp[a][u-x]+prices[x]);
                dp[a][u] = best;
            }
        }
        s.joint.finish(h,s.t,b ? label[0] : 0,g,c,A);
        // The triple has at least b neighbors in Z. Deduct its additional
        // neighbors in Z from this private excess cap at the end of search.
        s.cap = 6*(21+b)-C+5*b-s.t-2*dp[6][h];
        if (s.cap < 0) return false;
        for (int a = 0; a < 6; ++a) {
            int hits = c[a]+s.t*(label[0]>>a & 1);
            int minimum = inf;
            for (int u = max(0,3-hits); u <= h; ++u)
                minimum = min(minimum, dp[a][u]+hits+u-3);
            s.row[a] = A[a]+max(0,hits-3);
            s.partner[a] = A[a]-6*g[a]+c[a]+minimum;
        }
        return true;
    }

    // Choose forward edges of vertex order[k] as in §889. paid is the
    // total load in Z, tau is the current degree of the triple there.
    bool search(const Bound& s, int k, int paid, int tau) {
        int left = s.B-paid, isolated = 0;
        for (int j = k; j < n; ++j) isolated += !adj[order[j]];
        if (left < isolated) return false;
        int need = 0, privateHits = 0;
        for (int a = 0; a < 6; ++a) {
            // Every edge has at most one end in a given row. Its contribution
            // there is at most half its cost, or two thirds with a triple.
            int upper = load[a] + (fixedAt[a] > k ? (1+b)*left/(2+b) : 0);
            need += max(0, s.row[a]-upper);
            int shortfall = max(0, s.partner[a]-upper);
            if (shortfall > g[a]*b*(!(label[0]>>a & 1))) return false;
            privateHits += shortfall;
        }
        if (need > left-isolated || privateHits+tau+s.t > 6*b) return false;
        // Twice H equals paid + tau. Each new edge at the triple costs three.
        int maxTau = min(6*b-s.t-privateHits, tau+left/3);
        if (2*s.minH > s.B+maxTau) return false;
        if (k == n) {
            if (paid+tau < 2*s.minH || left > s.cap-tau+b) return false;
            int missed[6]{};
            if (b) {
                for (int i = 1; i < n; ++i)
                    if (!(label[i]&label[0]) && !(adj[0]>>i & 1) && !(adj[0]&adj[i]))
                        ++missed[countr_zero(unsigned(63^label[i]^label[0]))];
                int total = 0;
                for (int a = 0; a < 6; ++a) total += max(s.row[a]-load[a], missed[a]);
                // With no blank contact at the triple, every witness is private.
                if (total > left+(s.t ? s.delta : 0)) return false;
            }
            preliminary = true;
            return s.joint.check(left,(paid+tau)/2-s.minH,6*b-s.t-tau,
                                 s.t ? s.delta : 0,load,missed);
        }
        int i = order[k];
        unsigned choices = later[i];
        for (unsigned m = choices; m; m &= m-1)
            if (adj[i]&adj[countr_zero(m)]) choices ^= m & -m;
        for (unsigned set = choices;; set = (set-1)&choices) {
            if ((set || adj[i]) && popcount(set)*2 <= left) {
                int increase = 0, next = tau;
                for (unsigned m = set; m; m &= m-1) {
                    int j = countr_zero(m);
                    increase += q[j];
                    next += q[i]+q[j]-2;
                    adj[j] |= 1u<<i;
                    for (unsigned a = label[j]; a; a &= a-1) load[countr_zero(a)] += q[i];
                }
                for (unsigned a = label[i]; a; a &= a-1) load[countr_zero(a)] += increase;
                adj[i] |= set;
                if (search(s,k+1,paid+increase+q[i]*popcount(set),next)) return true;
                adj[i] ^= set;
                for (unsigned m = set; m; m &= m-1) {
                    int j = countr_zero(m);
                    adj[j] ^= 1u<<i;
                    for (unsigned a = label[j]; a; a &= a-1) load[countr_zero(a)] -= q[i];
                }
                for (unsigned a = label[i]; a; a &= a-1) load[countr_zero(a)] -= increase;
            }
            if (!set) break;
        }
        return false;
    }

    bool run(int p, int count) {
        b = p-21;
        n = 10-b;
        for (int& x : g) cin >> x;
        for (int i = 0; i < n; ++i) {
            cin >> label[i];
            q[i] = popcount(unsigned(label[i]))-1;
            assert(q[i] == 1+(i == 0 && b));
        }
        for (int a = 0; a < 6; ++a) {
            length[a] = g[a];
            for (int i = 0; i < n; ++i) length[a] += label[i]>>a & 1;
            six += length[a] == 6;
        }
        assert(six == 1 || six == 2);
        // Put the shortest rows first, then the most constrained labels.
        int priority[10]{};
        for (int i = 0; i < n; ++i) {
            order[i] = i;
            for (int a = 0; a < 6; ++a) if (label[i]>>a & 1)
                priority[i] += length[a] == 6 ? 100 : length[a] == 7 ? 10 : 0;
            for (int j = 0; j < n; ++j) priority[i] -= !(label[i]&label[j]);
        }
        sort(order,order+n,[&](int i,int j) { return priority[i] > priority[j]; });
        for (int k = 0; k < n; ++k) {
            int i = order[k];
            for (int a = 0; a < 6; ++a) if (label[i]>>a & 1) fixedAt[a] = k+1;
            for (int j = k+1; j < n; ++j) if (!(label[i]&label[order[j]]))
                later[i] |= 1u<<order[j];
        }
        vector<Bound> alt;
        for (int i = 0; i < count; ++i) {
            Bound s;
            if (prepare(s)) alt.push_back(s);
        }
        sort(alt.begin(),alt.end(),[](const auto& a,const auto& b) { return a.minH < b.minH; });
        for (const Bound& s : alt) if (search(s,0,0,0)) return true;
        return false;
    }
};
}

int main(int argc, char** argv) {
    assert(argc == 2);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string mode = argv[1];
    if (mode == "66" || mode == "67") {
        census(stoi(mode));
    } else {
        assert(mode == "21" || mode == "22");
        int count, good[3]{}, first[3]{}, total[3]{};
        while (cin >> count) {
            Inventory candidate;
            bool witness = candidate.run(stoi(mode),count);
            assert(cin);
            ++total[candidate.six];
            first[candidate.six] += candidate.preliminary;
            good[candidate.six] += witness;
        }
        assert(cin.eof());
        cout << total[1] << ' ' << total[2] << ' '
             << first[1] << ' ' << first[2] << ' ' << good[1] << ' ' << good[2] << '\n';
    }
}
