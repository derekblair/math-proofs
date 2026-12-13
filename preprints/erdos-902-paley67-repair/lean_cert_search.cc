// Untrusted search for the Lean certificates of the 18 residual seeds
// (lean/MathProofs/Erdos902/PaleyRepair/Certificates.lean).
//
// T = P67 - 66 on vertices 0..65. A state is a list F of reversed T-arcs (u,v), meaning that the
// arc u -> v of T is reversed in the repair. The semantics match the Lean checker
// (PaleyRepair/Search.lean):
//   * for a vertex set X and v not in X, v is blocked if some (v,u), u in X, lies in F;
//     otherwise the price of v is the number of u in X with T u -> v and (u,v) not in F;
//   * a 3-set X is cut if it has fewer than 5 unblocked candidates, or if |F| plus the sum of
//     the 5 smallest prices exceeds the budget 20;
//   * a branch on a 4-set Q enumerates the unblocked v (in increasing order) whose price fits.
// At each node the search tries every 3-set for a cut, and otherwise branches on the
// undominated 4-set with the fewest options.
//
// Output: one line per seed on stderr, "CERT centre skip <preorder>", where '#abc' is a cut on
// {a,b,c} and '!abcd' a branch on {a,b,c,d}, vertices encoded as chr(48 + v). lean_certs.py
// re-checks these certificates and emits the Lean literals.
#include <bits/stdc++.h>
using namespace std;
using U = __uint128_t;
constexpr int N = 66, BUDGET = 20;
static inline U bit(int a) { return (U)1 << a; }
static inline int pc(U x) {
  return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}
const U ALL = bit(N) - 1;
U inT[N];   // inT[u] = {v : T v -> u}
U flm[N];   // flm[u] = {v : the pair {u, v} is reversed}
vector<pair<int, int>> F;
long long nodes = 0, cuts = 0, branches = 0;
int maxDepth = 0;
string out;

// the in-neighbourhood of u in the current tournament (T with F reversed)
inline U inC(int u) { return inT[u] ^ flm[u]; }
void addArc(int u, int v) { F.push_back({u, v}); flm[u] ^= bit(v); flm[v] ^= bit(u); }
void popArc() { auto [u, v] = F.back(); F.pop_back(); flm[u] ^= bit(v); flm[v] ^= bit(u); }

// the least total price of 5 common dominators of {a, b, c} (1000 if fewer than 5 candidates)
int tripleNeed(int a, int b, int c) {
  U X = bit(a) | bit(b) | bit(c), blocked = 0, n[3];
  int idx = 0;
  for (int u : {a, b, c}) {
    blocked |= flm[u] & inT[u];          // (v, u) in F
    n[idx++] = ~inC(u) & ~flm[u] & ALL;  // T u -> v, not reversed: v must pay for u
  }
  U cand = ALL & ~X & ~blocked;
  U c3 = n[0] & n[1] & n[2];
  U c2 = ((n[0] & n[1]) | (n[0] & n[2]) | (n[1] & n[2])) & ~c3;
  U c1 = (n[0] | n[1] | n[2]) & ~c2 & ~c3;
  U c0 = ~(n[0] | n[1] | n[2]);
  int h[4] = {pc(c0 & cand), pc(c1 & cand), pc(c2 & cand), pc(c3 & cand)};
  int want = 5, price = 0;
  for (int k = 0; k < 4; k++) { int t = min(want, h[k]); price += t * k; want -= t; }
  return want ? 1000 : price;
}

struct Opt { int v; vector<int> us; };
vector<Opt> options(const array<int, 4>& q, int room) {
  U Q = bit(q[0]) | bit(q[1]) | bit(q[2]) | bit(q[3]);
  vector<Opt> res;
  for (int v = 0; v < N; v++) {
    if (Q & bit(v)) continue;
    bool ok = true;
    vector<int> us;
    for (int u : q) {
      if (inC(u) & bit(v)) continue;          // v already beats u
      if (flm[u] & bit(v)) { ok = false; break; }  // (v, u) in F: blocked
      us.push_back(u);
    }
    if (ok && (int)us.size() <= room) res.push_back({v, us});
  }
  return res;
}

void solve(int depth) {
  ++nodes;
  maxDepth = max(maxDepth, depth);
  int room = BUDGET - (int)F.size();
  for (int a = 0; a < N; a++)
    for (int b = a + 1; b < N; b++)
      for (int c = b + 1; c < N; c++)
        if (tripleNeed(a, b, c) > room) {
          ++cuts;
          out += '#'; out += char(48 + a); out += char(48 + b); out += char(48 + c);
          return;
        }
  int best = INT_MAX;
  array<int, 4> bq{};
  for (int a = 0; a < N; a++) {
    U ma = inC(a);
    for (int b = a + 1; b < N; b++) {
      U mb = ma & inC(b);
      for (int c = b + 1; c < N; c++) {
        U mc = mb & inC(c);
        for (int d = c + 1; d < N; d++) {
          if (mc & inC(d)) continue;  // dominated
          int k = (int)options({a, b, c, d}, room).size();
          if (k < best) { best = k; bq = {a, b, c, d}; }
        }
      }
    }
  }
  if (best == INT_MAX) { cerr << "WITNESS: property S4 reached\n"; exit(5); }
  ++branches;
  out += '!';
  for (int x : bq) out += char(48 + x);
  for (auto& o : options(bq, room)) {
    for (int u : o.us) addArc(u, o.v);
    solve(depth + 1);
    for (size_t i = 0; i < o.us.size(); i++) popArc();
  }
}

int main() {
  const int p = 67;
  set<int> sq;
  for (int t = 1; t < p; t++) sq.insert(t * t % p);
  auto arc = [&](int i, int j) { return i != j && sq.count(((j - i) % p + p) % p); };
  for (int u = 0; u < N; u++) {
    inT[u] = 0;
    for (int v = 0; v < N; v++) if (arc(v, u)) inT[u] |= bit(v);
  }
  vector<int> A;
  for (int x = 0; x < N; x++) if (arc(66, x)) A.push_back(x);
  long long total = 0;
  for (int centre : {0, 1}) {
    vector<int> M;  // the vertices of A beating the centre, in increasing order
    for (int x : A) if (x != centre && arc(x, centre)) M.push_back(x);
    int lo = centre == 0 ? -1 : 0, hi = centre == 0 ? -1 : (int)M.size() - 1;
    for (int skip = lo; skip <= hi; skip++) {
      F.clear();
      for (int i = 0; i < N; i++) flm[i] = 0;
      for (int i = 0; i < (int)M.size(); i++) if (i != skip) addArc(M[i], centre);
      nodes = cuts = branches = 0; maxDepth = 0; out.clear();
      solve(0);
      total += nodes;
      printf("centre %d skip %d seed %zu nodes %lld cuts %lld branches %lld depth %d\n", centre,
             skip, F.size(), nodes, cuts, branches, maxDepth);
      fprintf(stderr, "CERT %d %d %s\n", centre, skip, out.c_str());
    }
  }
  printf("TOTAL nodes %lld\n", total);
}
