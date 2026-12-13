// research/eg-diameter-four-hubs/lean-certificate/certgen.cpp -- refutation certificates for the
// kernel-checked completion checker of lean/MathProofs/ErdosGyarfas/DiameterFour/Completion.lean
// (PR #140), written as the modules
//     lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/Chart*/{Rows*,All}.lean  and
//     lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub44/Chart*/{Rows*,All}.lean.
//
// A chart fixes the edges near a root (E) and the vertices whose neighbourhood is complete
// (closed). For each row (a set of degree exceptions: the two hub labels of degree four, or the
// label and the degree of a single hub) this program searches for a refutation of the chart's
// initial state
//     P = edgesMask E,  A = {the pair p q of the two hubs, or p p for a single hub p},
//     S = closed vertices
// under the rules of `Completion.check`:
//   split i j Y N   -- ij is an edge (Y) or not (N)
//   sat u l C       -- l lists deg(u) distinct P-neighbours of u
//   cyc4 / cyc8     -- a C4 / C8 inside P
//   deg u l         -- every possible neighbour of u is in l, and |l| < deg(u)
//   far u v         -- the radius-two balls of u and v in the possible graph are disjoint
//   hole k          -- the state is the k-th separately refuted state
// The search follows the branch-and-propagate scheme of the dossier's enumerators
// (research/eg-diameter-four-hubs/two-degree-four/*.cpp): degree-forced edges, diameter clauses
// for chart-far pairs, branching on the smallest candidate set. Every certificate is replayed
// here with the exact semantics of the Lean checker before it is written, and large ones are
// cut into pieces of bounded size joined by holes. The certificates are untrusted data: the
// Lean kernel checks them.
//
// Usage: certgen CHART OUTDIR [ROWS_PER_FILE] [PIECE_LIMIT] [VARIANTS]
//   CHART is A, B1h, B1s, B2s or B2c (the charts of TwoDegreeFour44/Charts.lean) or S44-AB,
//   S44-AC, S44-Cs, S44-Cn or S44-F (the charts of SingleHub44/Charts.lean); the committed modules
//   are `certgen CHART OUTDIR 24 4000 32` (README.md in this folder).
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t U;
static inline U bit(int i) { return 1ULL << i; }
static inline int pc(U x) { return __builtin_popcountll(x); }
static inline int take(U& r) { int x = __builtin_ctzll(r); r &= r - 1; return x; }

// ---------------------------------------------------------------- chart
struct Chart {
  string name;                      // chart name
  string module, ns;                // prefix of the certificate modules and their namespace
  string data = "MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts";  // chart data
  int n = 0;
  vector<pair<int, int>> E;         // known edges
  vector<int> closed;               // vertices with complete neighbourhoods
  vector<vector<pair<int, int>>> rows;  // degree exceptions per row
  vector<int> hubs;                   // explicit hub labels when they are not a suffix of the rim
  bool singleHub = false;           // rows {(p, D)}: one hub p of degree D, initial non-edge p p
};

// The initial non-edge of a row: the two hubs, or the pair p p of a single hub p (a vertex is not
// its own neighbour, so this pair says nothing; `Completion.init` takes a pair).
pair<int, int> nonEdge(const Chart& c, const vector<pair<int, int>>& ex) {
  if (c.singleHub) return {ex[0].first, ex[0].first};
  return {ex[0].first, ex[1].first};
}
// The Lean name of a row: r_p_q for two hubs, r_p_D for a single hub p of degree D.
string rowName(const Chart& c, const vector<pair<int, int>>& ex) {
  string rn = "r";
  for (auto [u, dg] : ex) { rn += "_" + to_string(u); if (c.singleHub) rn += "_" + to_string(dg); }
  return rn;
}

Chart chartT44a() {
  Chart c; c.name = "A"; c.n = 44;
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA";
  c.ns = "MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA";
  for (int i = 1; i <= 3; i++) c.E.push_back({0, i});
  for (int i = 4; i <= 9; i++) c.E.push_back({1 + (i - 4) / 2, i});
  for (int i = 10; i <= 21; i++) c.E.push_back({4 + (i - 10) / 2, i});
  c.E.push_back({10, 14});
  int fresh = 22;
  for (int i = 10; i <= 21; i++) {
    int cap = (i == 10 || i == 14) ? 1 : 2;
    for (int k = 0; k < cap; k++) c.E.push_back({i, fresh++});
  }
  assert(fresh == 44);
  for (int i = 0; i < 22; i++) c.closed.push_back(i);
  for (int p = 22; p < 44; p++) for (int q = p + 1; q < 44; q++) c.rows.push_back({{p, 4}, {q, 4}});
  return c;
}

// The charts of case (b): the tree of depth three below x = 0 (children 1..3, 4..9, 10..21),
// edges inside layer three `hor`, and rim slots in order of their layer-three parents; `merge`
// gives the slots (parent, label) that reuse an existing rim label (a fold).
Chart chartTree(const string& name, const vector<pair<int, int>>& hor, const vector<int>& extraDeg,
                const vector<pair<int, int>>& merge, const vector<vector<pair<int, int>>>& rows) {
  Chart c; c.name = name; c.n = 44;
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Chart" + name;
  c.ns = c.module;
  for (int i = 1; i <= 3; i++) c.E.push_back({0, i});
  for (int i = 4; i <= 9; i++) c.E.push_back({1 + (i - 4) / 2, i});
  for (int i = 10; i <= 21; i++) c.E.push_back({4 + (i - 10) / 2, i});
  vector<int> h(44, 0);
  for (auto e : hor) { c.E.push_back(e); h[e.first]++; h[e.second]++; }
  int fresh = 22;
  for (int i = 10; i <= 21; i++) {
    int cap = 3 + extraDeg[i] - 1 - h[i];
    for (int k = 0; k < cap; k++) {
      int lab = -1;
      for (auto m : merge) if (m.first == i && k == 0) lab = m.second;
      if (lab < 0) lab = fresh++;
      c.E.push_back({i, lab});
    }
  }
  assert(fresh == 44);
  for (int i = 0; i < 22; i++) c.closed.push_back(i);
  c.rows = rows;
  return c;
}
// The order-44 charts of a single hub (single-hub/44.cpp, `init`): the tree below the far root 0
// (far neighbours 1, 2; third neighbour 3), the edge inside layer three of the charts AB (10 14),
// AC (10 18), Cs (18 19) and Cn (18 20), and the rim slots in the order of their layer-three
// parents. Chart F has no edge inside layer three and two folds: the two slots of 18 are reused as
// the first slots of 20 and 21. The rows put the hub at a rim label of branch C (below 18-21,
// owner 2 in 44.cpp) with an odd degree 5, 7, ..., 21.
Chart chartS44(const string& name) {
  int type = name == "Cn" ? 0 : name == "AB" ? 1 : name == "AC" ? 2 : name == "F" ? 3 : name == "Cs" ? 4 : -1;
  if (type < 0) { fprintf(stderr, "unknown chart\n"); exit(2); }
  Chart c; c.name = "S44-" + name; c.n = 44; c.singleHub = true;
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.Chart" + name;
  c.ns = c.module;
  c.data = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.Charts";
  vector<int> deg(44, 0);
  auto add = [&](int a, int b) { c.E.push_back({a, b}); deg[a]++; deg[b]++; };
  for (int i = 1; i <= 3; i++) add(0, i);
  for (int i = 4; i <= 9; i++) add(1 + (i - 4) / 2, i);
  for (int i = 10; i <= 21; i++) add(4 + (i - 10) / 2, i);
  if (type == 0) add(18, 20);
  if (type == 4) add(18, 19);
  if (type == 1) add(10, 14);
  if (type == 2) add(10, 18);
  int fresh = 22, merges[2] = {-1, -1};
  vector<int> owner(44, -1);
  for (int i = 10; i <= 21; i++) {
    int ns = 3 - deg[i];
    for (int j = 0; j < ns; j++) {
      if (type == 3 && j == 0 && (i == 20 || i == 21)) { assert(merges[i - 20] >= 22); add(i, merges[i - 20]); }
      else {
        if (type == 3 && i == 18) merges[j] = fresh;
        owner[fresh] = (i - 10) / 4;
        add(i, fresh++);
      }
    }
  }
  assert(fresh == 44);
  for (int i = 0; i < 22; i++) c.closed.push_back(i);
  for (int p = 22; p < 44; p++) if (owner[p] == 2)
    for (int D = 5; D <= 21; D += 2) c.rows.push_back({{p, D}});
  return c;
}

// The order-43 charts of single-hub/odd.cpp, `initNoRootC6`. Unlike the source's symmetry
// quotient, every eligible labelled horizontal edge is retained. The sole fold is the first
// rim slot of 18, reused as the first slot of 20.
Chart chartS43(int a, int b) {
  if (!(0 <= a && a < b && b < 12 && (a / 4 != b / 4 || a / 4 == 2))) {
    fprintf(stderr, "unknown S43 horizontal edge\n"); exit(2);
  }
  Chart c; c.name = "S43-" + to_string(a + 10) + "-" + to_string(b + 10); c.n = 43;
  c.singleHub = true;
  string suffix = to_string(a + 10) + "_" + to_string(b + 10);
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub43.Chart" + suffix;
  c.ns = c.module;
  c.data = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub43.Charts";
  vector<int> deg(43, 0);
  auto add = [&](int u, int v) { c.E.push_back({u, v}); deg[u]++; deg[v]++; };
  for (int i = 1; i <= 3; i++) add(0, i);
  for (int i = 4; i <= 9; i++) add(1 + (i - 4) / 2, i);
  for (int i = 10; i <= 21; i++) add(4 + (i - 10) / 2, i);
  add(a + 10, b + 10);
  int fresh = 22, fold = -1;
  for (int i = 10; i <= 21; i++) {
    int ns = 3 - deg[i];
    for (int j = 0; j < ns; j++) {
      if (i == 20 && j == 0) { assert(fold >= 22); add(i, fold); }
      else {
        if (i == 18 && j == 0) fold = fresh;
        if ((i - 10) / 4 == 2) c.hubs.push_back(fresh);
        add(i, fresh++);
      }
    }
  }
  assert(fresh == 43);
  for (int i = 0; i < 22; i++) c.closed.push_back(i);
  for (int p : c.hubs) for (int D = 4; D <= 20; D += 2) c.rows.push_back({{p, D}});
  return c;
}

// The order-42 chart of single-hub/odd.cpp with a far vertex on a C6: the merged tree (10
// below 4 and 6), no edge inside layer three, one rim slot below 10 and two below every other
// label of layer three, the same edges as `SingleHubHex42.E`. Every rim label is tried for the
// hub, at the odd degrees 5, 7, ..., 19.
Chart chartS42() {
  Chart c; c.name = "S42"; c.n = 42; c.singleHub = true;
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex42.Chart";
  c.ns = c.module;
  c.data = "MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex42.Charts";
  for (int i = 1; i <= 3; i++) c.E.push_back({0, i});
  for (int i = 4; i <= 9; i++) c.E.push_back({1 + (i - 4) / 2, i});
  c.E.push_back({4, 10}); c.E.push_back({6, 10}); c.E.push_back({4, 11}); c.E.push_back({5, 12});
  c.E.push_back({5, 13}); c.E.push_back({6, 14}); c.E.push_back({7, 15}); c.E.push_back({7, 16});
  c.E.push_back({8, 17}); c.E.push_back({8, 18}); c.E.push_back({9, 19}); c.E.push_back({9, 20});
  int fresh = 21;
  for (int l = 10; l <= 20; l++) {
    int ns = (l == 10) ? 1 : 2;
    for (int k = 0; k < ns; k++) c.E.push_back({l, fresh++});
  }
  assert(fresh == 42);
  for (int i = 0; i < 21; i++) c.closed.push_back(i);
  for (int p = 21; p < 42; p++) for (int D = 5; D <= 19; D += 2) c.rows.push_back({{p, D}});
  return c;
}

// The order-41 chart of single-hub/odd.cpp with a far vertex on a C6: the merged tree, no edge
// inside layer three, and one rim fold whose parents are the ordinary labels u < v
// (`S41-u-v`): the first rim slot of v is the first rim slot of u. Closed labels 0-20, rim
// labels 21-40. Every rim label is tried for the hub, at the even degrees 4, 6, ..., 20.
Chart chartS41(int u, int v) {
  Chart c; c.name = "S41-" + to_string(u) + "-" + to_string(v); c.n = 41; c.singleHub = true;
  string suffix = to_string(u) + "_" + to_string(v);
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Chart" + suffix;
  c.ns = c.module;
  c.data = "MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Charts";
  for (int i = 1; i <= 3; i++) c.E.push_back({0, i});
  for (int i = 4; i <= 9; i++) c.E.push_back({1 + (i - 4) / 2, i});
  c.E.push_back({4, 10}); c.E.push_back({6, 10}); c.E.push_back({4, 11}); c.E.push_back({5, 12});
  c.E.push_back({5, 13}); c.E.push_back({6, 14}); c.E.push_back({7, 15}); c.E.push_back({7, 16});
  c.E.push_back({8, 17}); c.E.push_back({8, 18}); c.E.push_back({9, 19}); c.E.push_back({9, 20});
  int fresh = 21, fold = -1;
  for (int l = 10; l <= 20; l++) {
    int ns = (l == 10) ? 1 : 2;
    for (int k = 0; k < ns; k++) {
      if (l == v && k == 0) { assert(fold >= 21); c.E.push_back({l, fold}); }
      else {
        if (l == u && k == 0) fold = fresh;
        c.E.push_back({l, fresh++});
      }
    }
  }
  assert(fresh == 41);
  for (int i = 0; i < 21; i++) c.closed.push_back(i);
  for (int p = 21; p < 41; p++) for (int D = 4; D <= 20; D += 2) c.rows.push_back({{p, D}});
  return c;
}

// The order-42 charts of single-hub/PROOF.md with one edge inside layer three and two folds:
// the full tree, the horizontal edge (a, b), and folds of type t below parents
//   1: {18, 20} and {18, 21}      2: {18, 20} and {19, 20}
// (`S42F-t-a-b`). The first slot of 20 is the first slot of 18; the first slot of 21 (type 1)
// or the second slot of 20 (type 2) is the second slot of 18 or the first slot of 19. Closed
// labels 0-21, rim labels 22-41. The hub is tried at every rim label of branch C, at the odd
// degrees 5, 7, ..., 19.
Chart chartS42F(int t, int a, int b) {
  Chart c; c.name = "S42F-" + to_string(t) + "-" + to_string(a) + "-" + to_string(b); c.n = 42;
  c.singleHub = true;
  string suffix = "T" + to_string(t) + "_" + to_string(a) + "_" + to_string(b);
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F.Chart" + suffix;
  c.ns = c.module;
  c.data = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F.Charts";
  vector<int> deg(42, 0);
  auto add = [&](int u, int v) { c.E.push_back({u, v}); deg[u]++; deg[v]++; };
  for (int i = 1; i <= 3; i++) add(0, i);
  for (int i = 4; i <= 9; i++) add(1 + (i - 4) / 2, i);
  for (int i = 10; i <= 21; i++) add(4 + (i - 10) / 2, i);
  add(a, b);
  // A vertex that is a parent of both folds cannot also have a flat neighbour.
  if ((t == 1 && deg[18] > 1) || (t == 2 && deg[20] > 1)) {
    fprintf(stderr, "infeasible chart\n"); exit(2);
  }
  int fresh = 22;
  map<pair<int, int>, int> label;  // slot (parent, index) -> rim label
  // A fold's slot below one parent is a slot below another: the first fold is (20, 0) = (18, 0);
  // the second is (21, 0) = (18, 1) in type 1 and (20, 1) = (19, 0) in type 2.
  auto target = [&](int l, int k) -> pair<int, int> {
    if (l == 20 && k == 0) return {18, 0};
    if (t == 1 && l == 21 && k == 0) return {18, 1};
    if (t == 2 && l == 20 && k == 1) return {19, 0};
    return {l, k};
  };
  auto slot = [&](int l, int k) -> int {
    pair<int, int> key = target(l, k);
    if (!label.count(key)) label[key] = fresh++;
    return label[key];
  };
  vector<int> nsOf(42, 0);
  for (int l = 10; l <= 21; l++) nsOf[l] = 3 - deg[l];
  for (int l = 10; l <= 21; l++) {
    for (int k = 0; k < nsOf[l]; k++) add(l, slot(l, k));
  }
  // A fold below a parent without a free slot: its edge is still in the chart.
  for (auto [l, k] : vector<pair<int, int>>{{20, 0}, {t == 1 ? 21 : 20, t == 1 ? 0 : 1}})
    if (k >= nsOf[l]) add(l, label[target(l, k)]);
  for (int i = 0; i < 22; i++) c.closed.push_back(i);
  for (auto& [key, lab] : label) if (key.first >= 18) {
    c.hubs.push_back(lab);
    for (int D = 5; D <= 19; D += 2) c.rows.push_back({{lab, D}});
  }
  return c;
}

// The order-42 charts of single-hub/PROOF.md with two edges inside layer three and no folds:
// the full tree, the two distinct horizontal edges (a1, b1) and (a2, b2) (a1 < b1, a2 < b2),
// and distinct rim slots below layer three. Closed labels 0-21, rim labels 22-41. The hub is
// tried at every rim label of branch C, at the odd degrees 5, 7, ..., 19 (`S42H-a1-b1-a2-b2`).
Chart chartS42H(int a1, int b1, int a2, int b2) {
  Chart c;
  c.name = "S42H-" + to_string(a1) + "-" + to_string(b1) + "-" + to_string(a2) + "-" + to_string(b2);
  c.n = 42;
  c.singleHub = true;
  string suffix = to_string(a1) + "_" + to_string(b1) + "_" + to_string(a2) + "_" + to_string(b2);
  c.module = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H.Chart" + suffix;
  c.ns = c.module;
  c.data = "MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H.Charts";
  vector<int> deg(42, 0);
  auto add = [&](int u, int v) { c.E.push_back({u, v}); deg[u]++; deg[v]++; };
  for (int i = 1; i <= 3; i++) add(0, i);
  for (int i = 4; i <= 9; i++) add(1 + (i - 4) / 2, i);
  for (int i = 10; i <= 21; i++) add(4 + (i - 10) / 2, i);
  add(a1, b1);
  add(a2, b2);
  int fresh = 22;
  for (int l = 10; l <= 21; l++) {
    int ns = 3 - deg[l];
    for (int k = 0; k < ns; k++) {
      if (l >= 18) {
        c.hubs.push_back(fresh);
        for (int D = 5; D <= 19; D += 2) c.rows.push_back({{fresh, D}});
      }
      add(l, fresh++);
    }
  }
  assert(fresh == 42);
  for (int i = 0; i < 22; i++) c.closed.push_back(i);
  return c;
}

Chart chartByName(const string& nm) {
  if (nm == "S42") return chartS42();
  if (nm.rfind("S42F-", 0) == 0) {
    int t, a, b;
    if (sscanf(nm.c_str() + 5, "%d-%d-%d", &t, &a, &b) == 3 && (t == 1 || t == 2) && 10 <= a && a < b && b <= 21 &&
        !((a < 14 && b < 14) || (a >= 14 && b < 18)))   // not inside one first branch
      return chartS42F(t, a, b);
  }
  if (nm.rfind("S42H-", 0) == 0) {
    int a1, b1, a2, b2;
    auto okEdge = [](int a, int b) {
      return 10 <= a && a < b && b <= 21 && !((a < 14 && b < 14) || (a >= 14 && b < 18));
    };
    if (sscanf(nm.c_str() + 5, "%d-%d-%d-%d", &a1, &b1, &a2, &b2) == 4 &&
        okEdge(a1, b1) && okEdge(a2, b2) && (a1 != a2 || b1 != b2))
      return chartS42H(a1, b1, a2, b2);
  }
  if (nm.rfind("S41-", 0) == 0) {
    int u, v;
    if (sscanf(nm.c_str() + 4, "%d-%d", &u, &v) == 2 && 10 <= u && u < v && v <= 20 && u != 10 && v != 10)
      return chartS41(u, v);
  }
  if (nm.rfind("S44-", 0) == 0) return chartS44(nm.substr(4));
  if (nm.rfind("S43-", 0) == 0) {
    int a, b;
    if (sscanf(nm.c_str() + 4, "%d-%d", &a, &b) == 2) return chartS43(a - 10, b - 10);
  }
  vector<int> ex(44, 0);
  if (nm == "B1h" || nm == "B1s") {
    ex[18] = 1;  // the hub of layer three
    vector<vector<pair<int, int>>> rows;
    for (int q = 22; q < 30; q++) rows.push_back({{18, 4}, {q, 4}});
    return chartTree(nm, {{14, 18}}, ex, {{20, nm == "B1h" ? 37 : 39}}, rows);
  }
  if (nm == "B2s") { ex[18] = ex[19] = 1; return chartTree(nm, {{10, 18}, {14, 19}}, ex, {}, {{{18, 4}, {19, 4}}}); }
  if (nm == "B2c") { ex[18] = ex[20] = 1; return chartTree(nm, {{10, 18}, {14, 20}}, ex, {}, {{{18, 4}, {20, 4}}}); }
  fprintf(stderr, "unknown chart\n"); exit(2);
}

// ---------------------------------------------------------------- state
int N; U FULL;
int delta[64];
struct State { U P[64]; U A[64]; U S; };

static inline U poss(const State& s, int u) {
  if (s.S & bit(u)) return s.P[u];
  return s.P[u] | (FULL & ~(s.A[u] | s.S | bit(u)));
}
static inline void addE(State& s, int i, int j) { s.P[i] |= bit(j); s.P[j] |= bit(i); }
static inline void addA(State& s, int i, int j) { s.A[i] |= bit(j); s.A[j] |= bit(i); }
static U ball2(const State& s, int x) {
  U b1 = bit(x) | poss(s, x), b2 = b1;
  for (U z = b1; z;) { int w = take(z); b2 |= poss(s, w); }
  return b2;
}
static bool farOK(const State& s, int u, int v) { return (ball2(s, u) & ball2(s, v)) == 0; }

// ---------------------------------------------------------------- certificate trees
enum Ty { SPLIT, SAT, CYC4, CYC8, DEG, FAR, HOLE, CYC16 };
struct Node { Ty t; int a = 0, b = 0; vector<int> l; int y = -1, z = -1; };
vector<Node> pool;
int mk(Ty t, int a, int b, int y = -1, int z = -1) { pool.push_back({t, a, b, {}, y, z}); return pool.size() - 1; }
int mkl(Ty t, int a, const vector<int>& l, int y = -1) { pool.push_back({t, a, 0, l, y, -1}); return pool.size() - 1; }

bool pathP(const State& s, int u, int v, int L, U seen, vector<int>& out) {
  if (L == 1) { if (s.P[u] & bit(v)) { out.push_back(v); return true; } return false; }
  for (U z = s.P[u] & ~seen; z;) {
    int w = take(z); if (w == v) continue;
    out.push_back(w);
    if (pathP(s, w, v, L - 1, seen | bit(w), out)) return true;
    out.pop_back();
  }
  return false;
}
// a C4 or C8 closed by adding uv: the cycle u, ..., v
bool cycleWith(const State& s, int u, int v, vector<int>& cyc) {
  for (int L : {3, 7}) {
    vector<int> out{u};
    if (pathP(s, u, v, L, bit(u) | bit(v), out)) { cyc = out; return true; }
  }
  return false;
}

struct Clause { int u, v; vector<pair<int, int>> pr; };
vector<Clause> clauses;
bool openLeaf = false;

int degLeaf(const State& s, int u) {
  U m = poss(s, u); vector<int> l; for (U z = m; z;) l.push_back(take(z));
  if ((int)l.size() >= delta[u]) { fprintf(stderr, "bad deg leaf\n"); exit(1); }
  return mkl(DEG, u, l);
}

int solve(State s);
int forceEdge(const State& s, int u, int v, int noLeaf) {
  if ((s.A[u] & bit(v)) || (s.P[u] & bit(v)) || u == v) { fprintf(stderr, "bad split\n"); exit(1); }
  vector<int> cyc; int y;
  State t = s; addE(t, u, v);
  if (cycleWith(s, u, v, cyc)) y = mkl(cyc.size() == 4 ? CYC4 : CYC8, 0, cyc);
  else {
    vector<int> sv;
    for (int w : {u, v}) if (pc(t.P[w]) == delta[w] && !(t.S & bit(w))) { t.S |= bit(w); sv.push_back(w); }
    y = solve(t);
    for (int k = (int)sv.size() - 1; k >= 0; k--) {
      int w = sv[k]; vector<int> nb; for (U z = t.P[w]; z;) nb.push_back(take(z));
      y = mkl(SAT, w, nb, y);
    }
  }
  return mk(SPLIT, u, v, y, noLeaf);
}

int solve(State s) {
  int bestU = -1; size_t bestK = 1000;
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    int need = delta[u] - pc(s.P[u]);
    if (need <= 0) { fprintf(stderr, "unsaturated full vertex\n"); exit(1); }
    U c = poss(s, u) & ~s.P[u]; int k = pc(c);
    if (k < need) return degLeaf(s, u);
    if (k == need) {
      int v = __builtin_ctzll(c);
      State t = s; addA(t, u, v);
      return forceEdge(s, u, v, degLeaf(t, u));
    }
    if ((size_t)k < bestK) { bestK = k; bestU = u; }
  }
  int bestC = -1; vector<pair<int, int>> bestLive;
  for (size_t ci = 0; ci < clauses.size(); ci++) {
    const Clause& C = clauses[ci]; bool sat = false; vector<pair<int, int>> live;
    for (auto [i, j] : C.pr) {
      if (s.P[i] & bit(j)) { sat = true; break; }
      if ((poss(s, i) & ~s.P[i]) & bit(j)) live.push_back({i, j});
    }
    if (sat) continue;
    if (live.empty()) {
      if (!farOK(s, C.u, C.v)) { fprintf(stderr, "far leaf fails\n"); exit(1); }
      return mk(FAR, C.u, C.v);
    }
    if (live.size() == 1) {
      auto [i, j] = live[0]; State t = s; addA(t, i, j);
      if (!farOK(t, C.u, C.v)) { fprintf(stderr, "unit far fails\n"); exit(1); }
      return forceEdge(s, i, j, mk(FAR, C.u, C.v));
    }
    if (live.size() < bestK) { bestK = live.size(); bestC = ci; bestLive = live; bestU = -1; }
  }
  if (bestU < 0 && bestC < 0) { openLeaf = true; return mk(FAR, 0, 0); }
  vector<pair<int, int>> cands; bool byVertex = bestU >= 0; int fu = 0, fv = 0;
  if (byVertex) { U c = poss(s, bestU) & ~s.P[bestU]; for (U z = c; z;) cands.push_back({bestU, take(z)}); fu = bestU; }
  else { cands = bestLive; fu = clauses[bestC].u; fv = clauses[bestC].v; }
  vector<State> states; State cur = s;
  for (auto [i, j] : cands) { states.push_back(cur); addA(cur, i, j); }
  int tail;
  if (byVertex) tail = degLeaf(cur, fu);
  else { if (!farOK(cur, fu, fv)) { fprintf(stderr, "final far fails\n"); exit(1); } tail = mk(FAR, fu, fv); }
  for (int k = (int)cands.size() - 1; k >= 0; k--) tail = forceEdge(states[k], cands[k].first, cands[k].second, tail);
  return tail;
}

// ---------------------------------------------------------------- replay (Lean semantics)
struct BigState { State s; };
vector<State> holeStates;  // states of the pieces referenced by holes
bool replay(int id, State s) {
  const Node& nd = pool[id];
  auto pbP = [&](int i, int j) { return i < N && j < N && (s.P[i] & bit(j)); };
  switch (nd.t) {
    case SPLIT: {
      if (!(nd.a < N && nd.b < N)) return false;
      State y = s, z = s;
      if (nd.a != nd.b) { addE(y, nd.a, nd.b); addA(z, nd.a, nd.b); } else return false;
      return replay(nd.y, y) && replay(nd.z, z);
    }
    case SAT: {
      int u = nd.a; if (u >= N) return false;
      set<int> seen; for (int a : nd.l) { if (a >= N || seen.count(a) || !pbP(u, a)) return false; seen.insert(a); }
      if ((int)nd.l.size() != delta[u]) return false;
      State t = s; t.S |= bit(u); return replay(nd.y, t);
    }
    case CYC4: {
      auto& l = nd.l; for (int a : l) if (a >= N) return false;
      return pbP(l[0], l[1]) && pbP(l[1], l[2]) && pbP(l[2], l[3]) && pbP(l[3], l[0]) && l[0] != l[2] && l[1] != l[3];
    }
    case CYC8: {
      auto& l = nd.l; for (int a : l) if (a >= N) return false;
      for (int k = 0; k < 8; k++) if (!pbP(l[k], l[(k + 1) % 8])) return false;
      set<int> st(l.begin(), l.end()); return st.size() == 8;
    }
    case CYC16: {
      auto& l = nd.l; if (l.size() != 16) return false;
      for (int a : l) if (a >= N) return false;
      for (int k = 0; k < 16; k++) if (!pbP(l[k], l[(k + 1) % 16])) return false;
      set<int> st(l.begin(), l.end()); return st.size() == 16;
    }
    case DEG: {
      int u = nd.a; if (u >= N) return false;
      U m = 0; for (int a : nd.l) if (a < 64) m |= bit(a);
      return (poss(s, u) & ~m) == 0 && (int)nd.l.size() < delta[u];
    }
    case FAR: return nd.a < N && nd.b < N && farOK(s, nd.a, nd.b);
    case HOLE: {
      if (nd.a >= (int)holeStates.size()) return false;
      const State& h = holeStates[nd.a];
      for (int i = 0; i < N; i++) if (h.P[i] != s.P[i] || h.A[i] != s.A[i]) return false;
      return h.S == s.S;
    }
  }
  return false;
}

// Whether a certificate has a `sat` or `deg` node at `u`, the Lean `Completion.mentions`: the
// checker reads the degree target of `u` only there.
bool mentionsHub(int id, int u) {
  const Node& nd = pool[id];
  if (nd.t == SPLIT) return mentionsHub(nd.y, u) || mentionsHub(nd.z, u);
  if (nd.t == SAT) return nd.a == u || mentionsHub(nd.y, u);
  if (nd.t == DEG) return nd.a == u;
  return false;
}

// ---------------------------------------------------------------- pieces
// Cut the tree into pieces of at most `limit` nodes; returns the root's residual size.
int limit, variants;
vector<int> sz;
vector<pair<int, State>> pieces;  // (root node of piece, state at root); in creation order
int nodeCount(int id) {
  const Node& nd = pool[id];
  if (nd.t == SPLIT) return 1 + nodeCount(nd.y) + nodeCount(nd.z);
  if (nd.t == SAT) return 1 + nodeCount(nd.y);
  return 1;
}
// returns residual size; may replace children by holes
int cut(int id, const State& s) {
  Node nd = pool[id];
  if (nd.t == SPLIT) {
    State y = s, z = s; addE(y, nd.a, nd.b); addA(z, nd.a, nd.b);
    int sy = cut(nd.y, y), szz = cut(nd.z, z);
    while (1 + sy + szz > limit) {
      if (sy >= szz) { pieces.push_back({pool[id].y, y}); pool[id].y = mk(HOLE, (int)pieces.size() - 1, 0); sy = 1; }
      else { pieces.push_back({pool[id].z, z}); pool[id].z = mk(HOLE, (int)pieces.size() - 1, 0); szz = 1; }
    }
    return 1 + sy + szz;
  }
  if (nd.t == SAT) {
    State t = s; t.S |= bit(nd.a);
    int sc = cut(nd.y, t);
    if (1 + sc > limit) { pieces.push_back({pool[id].y, t}); pool[id].y = mk(HOLE, (int)pieces.size() - 1, 0); sc = 1; }
    return 1 + sc;
  }
  return 1;
}

// ---------------------------------------------------------------- chart automorphisms
// A certificate found for the image of a row under a chart automorphism pi, relabelled by
// pi^{-1}, is a certificate for the row itself (the replay below checks it).
vector<vector<int>> autGens;  // generators: subtree swaps that preserve the chart
int relabel(int id, const vector<int>& m) {
  Node nd = pool[id];
  Node out = nd;
  if (nd.t == SPLIT || nd.t == FAR) { out.a = m[nd.a]; out.b = m[nd.b]; }
  if (nd.t == SAT || nd.t == DEG) out.a = m[nd.a];
  for (int& x : out.l) x = m[x];
  if (nd.t == SPLIT) { out.y = relabel(nd.y, m); out.z = relabel(nd.z, m); }
  if (nd.t == SAT) out.y = relabel(nd.y, m);
  pool.push_back(out);
  return pool.size() - 1;
}

// ---------------------------------------------------------------- emission
string hexOfBits(const vector<int>& bits) {
  if (bits.empty()) return "0";
  int mx = *max_element(bits.begin(), bits.end());
  vector<int> nib(mx / 4 + 1, 0); for (int b : bits) nib[b / 4] |= 1 << (b % 4);
  string s = "0x"; for (int k = (int)nib.size() - 1; k >= 0; k--) s += "0123456789abcdef"[nib[k]];
  return s;
}
string stateLit(const State& s) {
  vector<int> pb, ab, sb;
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { if (s.P[i] & bit(j)) pb.push_back(N * i + j); if (s.A[i] & bit(j)) ab.push_back(N * i + j); }
  for (int i = 0; i < N; i++) if (s.S & bit(i)) sb.push_back(i);
  return "(" + hexOfBits(pb) + ", " + hexOfBits(ab) + ", " + hexOfBits(sb) + ")";
}
void emitTerm(string& o, int id) {
  const Node& nd = pool[id];
  char buf[64];
  switch (nd.t) {
    case SPLIT: snprintf(buf, sizeof buf, "(.split %d %d ", nd.a, nd.b); o += buf; emitTerm(o, nd.y); o += ' '; emitTerm(o, nd.z); o += ')'; break;
    case SAT: snprintf(buf, sizeof buf, "(.sat %d [", nd.a); o += buf;
      for (size_t k = 0; k < nd.l.size(); k++) { if (k) o += ','; o += to_string(nd.l[k]); }
      o += "] "; emitTerm(o, nd.y); o += ')'; break;
    case CYC4: snprintf(buf, sizeof buf, "(.cyc4 %d %d %d %d)", nd.l[0], nd.l[1], nd.l[2], nd.l[3]); o += buf; break;
    case CYC8: o += "(.cyc8"; for (int k = 0; k < 8; k++) o += " " + to_string(nd.l[k]); o += ')'; break;
    case CYC16: o += "(.cyc16 [";
      for (size_t k = 0; k < nd.l.size(); k++) { if (k) o += ','; o += to_string(nd.l[k]); }
      o += "])"; break;
    case DEG: snprintf(buf, sizeof buf, "(.deg %d [", nd.a); o += buf;
      for (size_t k = 0; k < nd.l.size(); k++) { if (k) o += ','; o += to_string(nd.l[k]); }
      o += "])"; break;
    case FAR: snprintf(buf, sizeof buf, "(.far %d %d)", nd.a, nd.b); o += buf; break;
    case HOLE: snprintf(buf, sizeof buf, "(.hole %d)", nd.a); o += buf; break;
  }
}

// ---------------------------------------------------------------- universal hub-free fast solver
// Dispatched only for `U-*` chart families; all legacy chart commands above are unchanged.
static vector<int> uOpenV;

static bool baseCycleU(const State& s, vector<int>& cyc) {
  for (int a = 0; a < N; a++)
    for (int b = a + 1; b < N; b++)
      if (s.P[a] & bit(b)) {
        State tmp = s; tmp.P[a] ^= bit(b); tmp.P[b] ^= bit(a);
        if (cycleWith(tmp, a, b, cyc)) return true;
      }
  return false;
}

static int immediateFailLeafU(const State& s, U ignoreMask) {
  U b2[64];
  for (int i = 0; i < N; i++) b2[i] = ball2(s, i);
  for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++)
      if ((b2[i] & b2[j]) == 0) return mk(FAR, i, j);
  for (int u : uOpenV) {
    if ((s.S & bit(u)) || (ignoreMask & bit(u))) continue;
    int need = delta[u] - pc(s.P[u]);
    U c = poss(s, u) & ~s.P[u];
    if (pc(c) < need) return degLeaf(s, u);
  }
  return -1;
}

static int mkDeadYesU(const State& s, int u, int v, U ignoreMask) {
  vector<int> cyc;
  if (cycleWith(s, u, v, cyc)) return mkl(cyc.size() == 4 ? CYC4 : CYC8, 0, cyc);
  State ty = s; addE(ty, u, v);
  vector<int> sv;
  for (int w : {u, v})
    if (!(ignoreMask & bit(w)) && pc(ty.P[w]) == delta[w] && !(ty.S & bit(w))) {
      ty.S |= bit(w); sv.push_back(w);
    }
  int leaf = immediateFailLeafU(ty, ignoreMask);
  if (leaf < 0) { fprintf(stderr, "mkDeadYesU failed for (%d,%d)\n", u, v); exit(1); }
  for (int k = (int)sv.size() - 1; k >= 0; k--) {
    int w = sv[k]; vector<int> nb; for (U z = ty.P[w]; z;) nb.push_back(take(z));
    leaf = mkl(SAT, w, nb, leaf);
  }
  return leaf;
}

static int solveFastU(State s, U ignoreMask);

static int forceEdgeFastU(const State& s, int u, int v, int noLeaf, U ignoreMask) {
  if ((s.A[u] & bit(v)) || (s.P[u] & bit(v)) || u == v) { fprintf(stderr, "bad split %d %d\n", u, v); exit(1); }
  vector<int> cyc; int y;
  State t = s; addE(t, u, v);
  if (cycleWith(s, u, v, cyc)) y = mkl(cyc.size() == 4 ? CYC4 : CYC8, 0, cyc);
  else {
    vector<int> sv;
    for (int w : {u, v})
      if (!(ignoreMask & bit(w)) && pc(t.P[w]) == delta[w] && !(t.S & bit(w))) {
        t.S |= bit(w); sv.push_back(w);
      }
    y = solveFastU(t, ignoreMask);
    for (int k = (int)sv.size() - 1; k >= 0; k--) {
      int w = sv[k]; vector<int> nb; for (U z = t.P[w]; z;) nb.push_back(take(z));
      y = mkl(SAT, w, nb, y);
    }
  }
  return mk(SPLIT, u, v, y, noLeaf);
}

static int wrapDeadU(const State& s, const vector<pair<int, int>>& deadPr, U ignoreMask,
                     function<int(const State&)> cont) {
  vector<tuple<State, int, int>> steps;
  State cur = s;
  for (auto [u, v] : deadPr) {
    if ((cur.P[u] & bit(v)) || (cur.A[u] & bit(v)) || (cur.S & bit(u)) || (cur.S & bit(v))) continue;
    steps.push_back({cur, u, v});
    addA(cur, u, v);
  }
  int tail = cont(cur);
  for (int k = (int)steps.size() - 1; k >= 0; k--) {
    auto& [st, u, v] = steps[k];
    int y = mkDeadYesU(st, u, v, ignoreMask);
    tail = mk(SPLIT, u, v, y, tail);
  }
  return tail;
}

static int uMaxPool = 0;

static int solveFastU(State s, U ignoreMask) {
  if (openLeaf || (uMaxPool > 0 && (int)pool.size() > uMaxPool)) { openLeaf = true; return mk(FAR, 0, 0); }
  {
    U b2[64];
    for (int i = 0; i < N; i++) b2[i] = ball2(s, i);
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++)
        if ((b2[i] & b2[j]) == 0) return mk(FAR, i, j);
  }
  U dead[64] = {};
  for (size_t a = 0; a < uOpenV.size(); a++) {
    int u = uOpenV[a];
    if (s.S & bit(u)) continue;
    U cand = poss(s, u) & ~s.P[u];
    for (U z = cand; z;) {
      int v = take(z);
      if (v <= u) continue;
      vector<int> cyc;
      if (cycleWith(s, u, v, cyc)) {
        dead[u] |= bit(v); dead[v] |= bit(u);
      } else {
        State ty = s; addE(ty, u, v);
        bool satAny = false;
        for (int w : {u, v})
          if (!(ignoreMask & bit(w)) && pc(ty.P[w]) == delta[w] && !(ty.S & bit(w))) {
            ty.S |= bit(w); satAny = true;
          }
        if (satAny && immediateFailLeafU(ty, ignoreMask) >= 0) {
          dead[u] |= bit(v); dead[v] |= bit(u);
        }
      }
    }
  }
  int bestU = -1; size_t bestK = 1000;
  for (int u : uOpenV) {
    if ((s.S & bit(u)) || (ignoreMask & bit(u))) continue;
    int need = delta[u] - pc(s.P[u]);
    if (need <= 0) { fprintf(stderr, "unsaturated full vertex %d\n", u); exit(1); }
    U c = poss(s, u) & ~s.P[u];
    U d = c & dead[u];
    U live = c & ~d;
    int kl = pc(live);
    if (kl < need) {
      vector<pair<int, int>> dpr; for (U z = d; z;) dpr.push_back({u, take(z)});
      return wrapDeadU(s, dpr, ignoreMask, [&](const State& st) { return degLeaf(st, u); });
    }
    if (kl == need) {
      vector<pair<int, int>> dpr; for (U z = d; z;) dpr.push_back({u, take(z)});
      int v = __builtin_ctzll(live);
      return wrapDeadU(s, dpr, ignoreMask, [&](const State& st) {
        State tn = st; addA(tn, u, v);
        return forceEdgeFastU(st, u, v, degLeaf(tn, u), ignoreMask);
      });
    }
    if ((size_t)kl < bestK) { bestK = kl; bestU = u; }
  }
  int bestC = -1; vector<pair<int, int>> bestLive, bestDeadPr;
  for (size_t ci = 0; ci < clauses.size(); ci++) {
    const Clause& C = clauses[ci];
    bool sat = false;
    vector<pair<int, int>> live, deadPr;
    for (auto [i, j] : C.pr) {
      if (s.P[i] & bit(j)) { sat = true; break; }
      if ((poss(s, i) & ~s.P[i]) & bit(j)) {
        if (dead[i] & bit(j)) deadPr.push_back({i, j});
        else live.push_back({i, j});
      }
    }
    if (sat) continue;
    if (live.empty()) {
      return wrapDeadU(s, deadPr, ignoreMask, [&](const State& st) {
        if (!farOK(st, C.u, C.v)) { fprintf(stderr, "far leaf fail\n"); exit(1); }
        return mk(FAR, C.u, C.v);
      });
    }
    if (live.size() == 1) {
      auto [i, j] = live[0];
      return wrapDeadU(s, deadPr, ignoreMask, [&](const State& st) {
        State tn = st; addA(tn, i, j);
        if (!farOK(tn, C.u, C.v)) { fprintf(stderr, "unit far fail\n"); exit(1); }
        return forceEdgeFastU(st, i, j, mk(FAR, C.u, C.v), ignoreMask);
      });
    }
    if (live.size() < bestK) {
      bestK = live.size(); bestC = ci; bestLive = live; bestDeadPr = deadPr; bestU = -1;
    }
  }
  if (bestU < 0 && bestC < 0) { openLeaf = true; return mk(FAR, 0, 0); }

  bool byVertex = bestU >= 0;
  vector<pair<int, int>> cands, deadPr;
  int fu = 0, fv = 0;
  if (byVertex) {
    U c = poss(s, bestU) & ~s.P[bestU];
    for (U z = c & dead[bestU]; z;) deadPr.push_back({bestU, take(z)});
    for (U z = c & ~dead[bestU]; z;) cands.push_back({bestU, take(z)});
    fu = bestU;
  } else {
    cands = bestLive; deadPr = bestDeadPr;
    fu = clauses[bestC].u; fv = clauses[bestC].v;
  }
  return wrapDeadU(s, deadPr, ignoreMask, [&](const State& st0) {
    vector<State> states; State cur = st0;
    for (auto [i, j] : cands) { states.push_back(cur); addA(cur, i, j); }
    int tail;
    if (byVertex) tail = degLeaf(cur, fu);
    else { if (!farOK(cur, fu, fv)) { fprintf(stderr, "final far fail\n"); exit(1); } tail = mk(FAR, fu, fv); }
    for (int k = (int)cands.size() - 1; k >= 0; k--)
      tail = forceEdgeFastU(states[k], cands[k].first, cands[k].second, tail, ignoreMask);
    return tail;
  });
}

// Solve a chart on N vertices with initial state `init N E (List.range nClosed) initA initB`,
// degree targets `baseEx` (usually empty = all cubic), ignoring vertices in `ignoreMask`.
// Returns root id in `pool`, populates `pieces`, verifies exact replay and `mentions = false`.
static int solveUniversalChart(int nVerts, const vector<pair<int, int>>& E, int nClosed,
                               int initA, int initB, const vector<pair<int, int>>& baseEx,
                               U ignoreMask, int& totalNodesOut) {
  N = nVerts; FULL = (N == 64) ? ~0ULL : bit(N) - 1;
  State S0{};
  for (auto [a, b] : E) addE(S0, a, b);
  for (int i = 0; i < nClosed; i++) S0.S |= bit(i);
  addA(S0, initA, initB);
  uOpenV.clear(); for (int i = nClosed; i < N; i++) uOpenV.push_back(i);
  for (int i = 0; i < N; i++) delta[i] = 3;
  for (auto [u, dg] : baseEx) delta[u] = dg;

  pool.clear(); pieces.clear(); holeStates.clear();
  int rt = -1;
  vector<int> bc;
  if (baseCycleU(S0, bc)) {
    rt = mkl(bc.size() == 4 ? CYC4 : CYC8, 0, bc);
  } else {
    int d[64][64];
    for (int s = 0; s < N; s++) {
      fill(d[s], d[s] + N, 99); d[s][s] = 0;
      queue<int> q; q.push(s);
      while (!q.empty()) {
        int x = q.front(); q.pop();
        for (U z = S0.P[x]; z;) { int y = take(z); if (d[s][y] == 99) { d[s][y] = d[s][x] + 1; q.push(y); } }
      }
    }
    vector<pair<pair<int, int>, vector<int>>> unsafe;
    for (size_t a = 0; a < uOpenV.size(); a++)
      for (size_t b = a + 1; b < uOpenV.size(); b++) {
        vector<int> cyc;
        if (cycleWith(S0, uOpenV[a], uOpenV[b], cyc)) unsafe.push_back({{uOpenV[a], uOpenV[b]}, cyc});
      }
    State S1 = S0;
    for (auto& e : unsafe) addA(S1, e.first.first, e.first.second);
    clauses.clear();
    for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (d[a][b] > 4) {
      int da = 99, db = 99;
      for (int r : uOpenV) { da = min(da, d[a][r]); db = min(db, d[b][r]); }
      if (da + db < 3) continue;
      Clause cl{a, b, {}};
      for (size_t x = 0; x < uOpenV.size(); x++) for (size_t y = x + 1; y < uOpenV.size(); y++) {
        int i = uOpenV[x], j = uOpenV[y];
        if (!(S1.A[i] & bit(j)) && (d[a][i] + d[b][j] <= 3 || d[a][j] + d[b][i] <= 3)) cl.pr.push_back({i, j});
      }
      clauses.push_back(cl);
    }
    openLeaf = false;
    rt = solveFastU(S1, ignoreMask);
    if (openLeaf) { fprintf(stderr, "OPEN leaf in universal solver!\n"); exit(1); }
    for (int k = (int)unsafe.size() - 1; k >= 0; k--) {
      int y = mkl(unsafe[k].second.size() == 4 ? CYC4 : CYC8, 0, unsafe[k].second);
      rt = mk(SPLIT, unsafe[k].first.first, unsafe[k].first.second, y, rt);
    }
  }
  totalNodesOut = nodeCount(rt);
  if (!replay(rt, S0)) { fprintf(stderr, "universal replay failed\n"); exit(1); }
  for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(rt, i)) {
    fprintf(stderr, "universal cert mentions ignored vertex %d\n", i); exit(1);
  }
  cut(rt, S0);
  for (auto& p : pieces) holeStates.push_back(p.second);
  for (size_t k = 0; k < pieces.size(); k++) {
    if (!replay(pieces[k].first, pieces[k].second)) { fprintf(stderr, "piece %zu replay failed\n", k); exit(1); }
    for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(pieces[k].first, i)) {
      fprintf(stderr, "piece %zu mentions ignored vertex %d\n", k, i); exit(1);
    }
  }
  if (!replay(rt, S0)) { fprintf(stderr, "post-cut root replay failed\n"); exit(1); }
  return rt;
}

static string listLit(const vector<int>& xs) {
  string s = "[";
  for (size_t k = 0; k < xs.size(); k++) { if (k) s += ", "; s += to_string(xs[k]); }
  return s + "]";
}

static void emitUniversalBlock(string& out, const string& tag, int nVerts,
                               const string& initExpr, const string& hubSetExpr,
                               int rt, bool singleHubTarget, int singleP) {
  int np = (int)pieces.size();
  auto rList = [&](int k) {
    string t = "[";
    for (int j = 0; j < k; j++) { if (j) t += ", "; t += stateLit(pieces[j].second); }
    return t + "]";
  };
  for (int k = 0; k < np; k++) {
    string pcStr; emitTerm(pcStr, pieces[k].first);
    string st = stateLit(pieces[k].second);
    out += "noncomputable def " + tag + "_c" + to_string(k) + " : Cert :=\n  " + pcStr + "\n\n";
    out += "theorem " + tag + "_chk" + to_string(k) + " : check " + to_string(nVerts) + " " + rList(k) +
           " [] " + tag + "_c" + to_string(k) + " " + st + ".1 " + st + ".2.1 " + st + ".2.2 = true := by decide +kernel\n";
    if (singleHubTarget) {
      out += "theorem " + tag + "_nm" + to_string(k) + " : mentions " + tag + "_c" + to_string(k) +
             " " + to_string(singleP) + " = false := by decide +kernel\n\n";
    } else {
      out += "theorem " + tag + "_nm" + to_string(k) + " : ((" + hubSetExpr + ").all fun p => !mentions " +
             tag + "_c" + to_string(k) + " p) = true := by decide +kernel\n\n";
    }
  }
  string rtStr; emitTerm(rtStr, rt);
  out += "noncomputable def " + tag + "_c : Cert :=\n  " + rtStr + "\n\n";
  out += "theorem " + tag + "_chk : check " + to_string(nVerts) + " " + rList(np) + " [] " + tag +
         "_c " + initExpr + ".1 " + initExpr + ".2.1 " + initExpr + ".2.2 = true := by decide +kernel\n";
  if (singleHubTarget) {
    out += "theorem " + tag + "_nm : mentions " + tag + "_c " + to_string(singleP) + " = false := by decide +kernel\n\n";
    out += "theorem " + tag + " (D : ℕ) : Refuted " + to_string(nVerts) + " [(" + to_string(singleP) +
           ", D)] " + initExpr + " := by\n";
  } else {
    out += "theorem " + tag + "_nm : ((" + hubSetExpr + ").all fun p => !mentions " + tag +
           "_c p) = true := by decide +kernel\n\n";
    out += "theorem " + tag + " (p D : ℕ) (hp : p ∈ " + hubSetExpr + ") : Refuted " + to_string(nVerts) +
           " [(p, D)] " + initExpr + " := by\n";
  }
  for (int k = 0; k < np; k++) {
    string hr = "refuted_nil";
    for (int j = k - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
    string hm = singleHubTarget ? (tag + "_nm" + to_string(k))
                                : ("(by simpa using List.all_eq_true.mp " + tag + "_nm" + to_string(k) + " p hp)");
    out += "  have hp" + to_string(k) + " : Refuted " + to_string(nVerts) + " [(" +
           (singleHubTarget ? to_string(singleP) : "p") + ", D)] " + stateLit(pieces[k].second) + " :=\n";
    out += "    check_sound (R := " + rList(k) + ") " + hr + " " + tag + "_c" + to_string(k) +
           " _ _ _ (check_one_of_nil _ _ _ " + hm + " " + tag + "_chk" + to_string(k) + ")\n";
  }
  string hr = "refuted_nil";
  for (int j = np - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
  string hm = singleHubTarget ? (tag + "_nm")
                              : ("(by simpa using List.all_eq_true.mp " + tag + "_nm p hp)");
  out += "  exact check_sound (R := " + rList(np) + ") " + hr + " " + tag + "_c _ _ _ (check_one_of_nil _ _ _ " +
         hm + " " + tag + "_chk)\n\n";
}

static void runUS41Hex(const string& outdir) {
  auto buildHexE = [&](int u, int v) {
    vector<pair<int, int>> E;
    auto add = [&](int a, int b) { E.push_back({a, b}); };
    for (int i = 1; i <= 3; i++) add(0, i);
    for (int i = 4; i <= 9; i++) add(1 + (i - 4) / 2, i);
    add(4,10); add(6,10); add(4,11); add(5,12); add(5,13); add(6,14);
    add(7,15); add(7,16); add(8,17); add(8,18); add(9,19); add(9,20);
    int fresh = 21, fold = -1;
    for (int l = 10; l <= 20; l++) {
      int ns = (l == 10) ? 1 : 2;
      for (int k = 0; k < ns; k++) {
        if (l == v && k == 0) add(l, fold);
        else { if (l == u && k == 0) fold = fresh; add(l, fresh++); }
      }
    }
    assert(fresh == 41);
    return E;
  };
  auto writeFile = [&](const string& fname, const string& body) {
    FILE* f = fopen(fname.c_str(), "w");
    if (!f) { perror(fname.c_str()); exit(1); }
    fputs(body.c_str(), f);
    fclose(f);
  };
  // 1. Certs11_12.lean
  {
    auto E = buildHexE(11, 12);
    vector<int> bulk; U bulkMask = 0;
    for (int p = 21; p < 41; p++) if (p != 22) { bulk.push_back(p); bulkMask |= bit(p); }
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Chart\n\n"
                 "/-!\n# Certificates for `SingleHubHex41`, fold `(11, 12)`\n\nGenerated by `certgen.cpp U-S41Hex`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n\nopen Completion\n\n";
    out += "def bulk11_12 : List ℕ := " + listLit(bulk) + "\n\n";
    int n1 = 0, n2 = 0;
    int rt1 = solveUniversalChart(41, E, 21, 0, 0, {}, bulkMask, n1);
    emitUniversalBlock(out, "ref11_12_bulk", 41, "(init 41 (E 11 12) cl 0 0)", "bulk11_12", rt1, false, 0);
    int rt2 = solveUniversalChart(41, E, 21, 0, 0, {}, bit(22), n2);
    emitUniversalBlock(out, "ref11_12_22", 41, "(init 41 (E 11 12) cl 0 0)", "", rt2, true, 22);
    out += "theorem refuted_11_12 (p D : ℕ) (hp : 21 ≤ p) (hp' : p < 41) :\n"
           "    Refuted 41 [(p, D)] (init 41 (E 11 12) cl 0 0) := by\n"
           "  by_cases h22 : p = 22\n"
           "  · subst h22; exact ref11_12_22 D\n"
           "  · refine ref11_12_bulk p D ?_\n"
           "    interval_cases p <;> first | exact absurd rfl h22 | decide\n\n"
           "end MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n";
    writeFile(outdir + "/Certs11_12.lean", out);
    fprintf(stderr, "U-S41Hex 11-12: bulk=%d nodes, p22=%d nodes\n", n1, n2);
  }
  // 2. Certs17_19_Bulk.lean, Certs17_19_P21.lean, Certs17_19_P34.lean, Certs.lean
  {
    auto E = buildHexE(17, 19);
    vector<int> bulk; U bulkMask = 0;
    for (int p = 21; p < 41; p++) if (p != 21 && p != 34) { bulk.push_back(p); bulkMask |= bit(p); }
    int nB = 0, n21 = 0, n34 = 0;
    {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Chart\n\n"
                   "/-!\n# Certificates for `SingleHubHex41`, fold `(17, 19)`, 18 bulk hubs\n\nGenerated by `certgen.cpp U-S41Hex`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n\nopen Completion\n\n";
      out += "def bulk17_19 : List ℕ := " + listLit(bulk) + "\n\n";
      int rt = solveUniversalChart(41, E, 21, 0, 0, {}, bulkMask, nB);
      emitUniversalBlock(out, "ref17_19_bulk", 41, "(init 41 (E 17 19) cl 0 0)", "bulk17_19", rt, false, 0);
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n";
      writeFile(outdir + "/Certs17_19_Bulk.lean", out);
    }
    {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Chart\n\n"
                   "/-!\n# Certificates for `SingleHubHex41`, fold `(17, 19)`, hub `21`\n\nGenerated by `certgen.cpp U-S41Hex`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n\nopen Completion\n\n";
      int rt = solveUniversalChart(41, E, 21, 0, 0, {}, bit(21), n21);
      emitUniversalBlock(out, "ref17_19_21", 41, "(init 41 (E 17 19) cl 0 0)", "", rt, true, 21);
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n";
      writeFile(outdir + "/Certs17_19_P21.lean", out);
    }
    {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Chart\n\n"
                   "/-!\n# Certificates for `SingleHubHex41`, fold `(17, 19)`, hub `34`\n\nGenerated by `certgen.cpp U-S41Hex`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n\nopen Completion\n\n";
      int rt = solveUniversalChart(41, E, 21, 0, 0, {}, bit(34), n34);
      emitUniversalBlock(out, "ref17_19_34", 41, "(init 41 (E 17 19) cl 0 0)", "", rt, true, 34);
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n";
      writeFile(outdir + "/Certs17_19_P34.lean", out);
    }
    {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Certs11_12\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Certs17_19_Bulk\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Certs17_19_P21\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Certs17_19_P34\n\n"
                   "/-!\n# Assembly of `SingleHubHex41` certificates\n\nGenerated by `certgen.cpp U-S41Hex`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n\nopen Completion\n\n"
                   "theorem refuted_17_19 (p D : ℕ) (hp : 21 ≤ p) (hp' : p < 41) :\n"
                   "    Refuted 41 [(p, D)] (init 41 (E 17 19) cl 0 0) := by\n"
                   "  by_cases h21 : p = 21\n"
                   "  · subst h21; exact ref17_19_21 D\n"
                   "  by_cases h34 : p = 34\n"
                   "  · subst h34; exact ref17_19_34 D\n"
                   "  refine ref17_19_bulk p D ?_\n"
                   "  interval_cases p <;> first | exact absurd rfl h21 | exact absurd rfl h34 | decide\n\n"
                   "end MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41\n";
      writeFile(outdir + "/Certs.lean", out);
    }
    fprintf(stderr, "U-S41Hex 17-19: bulk=%d, p21=%d, p34=%d nodes\n", nB, n21, n34);
  }
}

static void runUS41H(const string& outdir) {
  // 256-element stabilizer of {18, 20} inside treeAut
  vector<array<int, 12>> stab;
  for (int sw = 0; sw < 2; sw++) for (int t = 0; t < 128; t++) {
    array<int, 12> p;
    for (int b = 0; b < 2; b++) {
      int k = (t >> (3 * b)) & 7;
      for (int v = 0; v < 4; v++) {
        int i = v / 2, j = v % 2;
        int u = i ^ (k & 1), w = j ^ ((k >> (1 + i)) & 1);
        int B = sw ? 1 - b : b;
        p[4 * b + v] = 4 * B + 2 * u + w;
      }
    }
    int s2 = (t >> 6) & 1;
    for (int v = 0; v < 4; v++) p[8 + v] = 8 + (s2 ? (v ^ 2) : v);
    stab.push_back(p);
  }
  vector<pair<int, int>> elig;
  for (int a = 0; a < 12; a++) for (int b = a + 1; b < 12; b++)
    if (a / 4 != b / 4 || a / 4 == 2) elig.push_back({a, b});
  set<vector<pair<int, int>>> seen;
  vector<tuple<int, int, int, int>> orbits;
  for (size_t i = 0; i < elig.size(); i++) for (size_t j = i + 1; j < elig.size(); j++) {
    vector<pair<int, int>> h = {elig[i], elig[j]};
    sort(h.begin(), h.end());
    if (seen.count(h)) continue;
    for (auto& p : stab) {
      vector<pair<int, int>> e;
      for (auto [a, b] : h) e.push_back(minmax(p[a], p[b]));
      sort(e.begin(), e.end());
      seen.insert(e);
    }
    int a1 = h[0].first + 10, b1 = h[0].second + 10, a2 = h[1].first + 10, b2 = h[1].second + 10;
    int d18 = (18 == a1 || 18 == b1) + (18 == a2 || 18 == b2);
    int d20 = (20 == a1 || 20 == b1) + (20 == a2 || 20 == b2);
    if (d18 >= 2 || d20 >= 2) continue;
    orbits.push_back({a1, b1, a2, b2});
  }
  fprintf(stderr, "U-S41H: %zu feasible orbits\n", orbits.size());
  auto writeFile = [&](const string& fname, const string& body) {
    FILE* f = fopen(fname.c_str(), "w");
    if (!f) { perror(fname.c_str()); exit(1); }
    fputs(body.c_str(), f);
    fclose(f);
  };
  int splitAt = (int)orbits.size() / 2;
  long long totalNodes = 0;
  for (int part = 0; part < 2; part++) {
    int lo = part == 0 ? 0 : splitAt;
    int hi = part == 0 ? splitAt : (int)orbits.size();
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H.Chart\n\n"
                 "/-!\n# Certificates for `SingleHub41H`, part " + to_string(part) +
                 "\n\nGenerated by `certgen.cpp U-S41H`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H\n\nopen Completion\n\n";
    for (int idx = lo; idx < hi; idx++) {
      auto [a1, b1, a2, b2] = orbits[idx];
      vector<pair<int, int>> E;
      int deg[41] = {};
      auto add = [&](int u, int v) { E.push_back({u, v}); deg[u]++; deg[v]++; };
      for (int i = 1; i <= 3; i++) add(0, i);
      for (int i = 4; i <= 9; i++) add(1 + (i - 4) / 2, i);
      for (int i = 10; i <= 21; i++) add(4 + (i - 10) / 2, i);
      add(a1, b1); add(a2, b2);
      int fresh = 22, fold = -1;
      U hubMask = 0;
      for (int l = 10; l <= 21; l++) {
        int ns = 3 - deg[l];
        for (int k = 0; k < ns; k++) {
          if (l == 20 && k == 0) add(l, fold);
          else {
            if (l == 18 && k == 0) fold = fresh;
            if (l >= 18) hubMask |= bit(fresh);
            add(l, fresh++);
          }
        }
      }
      assert(fresh == 41);
      int nc = 0;
      int rt = solveUniversalChart(41, E, 22, 0, 0, {}, hubMask, nc);
      totalNodes += nc;
      string sp = to_string(a1) + "_" + to_string(b1) + "_" + to_string(a2) + "_" + to_string(b2);
      string args = to_string(a1) + " " + to_string(b1) + " " + to_string(a2) + " " + to_string(b2);
      emitUniversalBlock(out, "ref_" + sp, 41, "(init 41 (E " + args + ") cl 0 0)",
                         "(hubs " + args + ")", rt, false, 0);
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H\n";
    writeFile(outdir + "/Certs0" + to_string(part) + ".lean", out);
  }
  // Assembly Certificates.lean
  {
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H.Certs00\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H.Certs01\n\n"
                 "/-!\n# Assembly of all 49 feasible `SingleHub41H` orbit certificates\n\n"
                 "Generated by `certgen.cpp U-S41H`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H\n\nopen Completion\n\n"
                 "def orbitSpecs : List ((ℕ × ℕ) × (ℕ × ℕ)) := [\n";
    for (size_t k = 0; k < orbits.size(); k++) {
      auto [a1, b1, a2, b2] = orbits[k];
      out += "  ((" + to_string(a1) + ", " + to_string(b1) + "), (" + to_string(a2) + ", " + to_string(b2) + "))";
      out += (k + 1 < orbits.size()) ? ",\n" : "]\n\n";
    }
    out += "theorem refuted (a₁ b₁ a₂ b₂ p D : ℕ) (hspec : ((a₁, b₁), (a₂, b₂)) ∈ orbitSpecs)\n"
           "    (hp : p ∈ hubs a₁ b₁ a₂ b₂) :\n"
           "    Refuted 41 [(p, D)] (init 41 (E a₁ b₁ a₂ b₂) cl 0 0) := by\n"
           "  simp only [orbitSpecs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hspec\n"
           "  rcases hspec with";
    for (size_t k = 0; k < orbits.size(); k++) {
      out += (k == 0 ? " " : " |\n    ");
      out += "⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩";
    }
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbits.size(); k++) {
      auto [a1, b1, a2, b2] = orbits[k];
      string sp = to_string(a1) + "_" + to_string(b1) + "_" + to_string(a2) + "_" + to_string(b2);
      out += "    ref_" + sp + " p D hp" + (k + 1 < orbits.size() ? ",\n" : "]\n\n");
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H\n";
    writeFile(outdir + "/Certificates.lean", out);
  }
  fprintf(stderr, "U-S41H: total %lld nodes across %zu orbits (2 files)\n", totalNodes, orbits.size());
}

// ============================================================================
// Universal generators for MixedHub45 (`U-M45`) and TwoDegreeFour42 (`U-T42`)
// Matching `TreeChart.lean` and `MergedChart.lean` vertex numbering exactly.
// ============================================================================

static int tcSwapSub(int b, int i) {
  if (i == 4 + 2 * b) return 5 + 2 * b;
  if (i == 5 + 2 * b) return 4 + 2 * b;
  if (10 + 4 * b <= i && i < 12 + 4 * b) return i + 2;
  if (12 + 4 * b <= i && i < 14 + 4 * b) return i - 2;
  return i;
}
static int tcSwapLeaves(int p, int i) {
  int c0 = 10 + 2 * (p - 4), c1 = c0 + 1;
  if (i == c0) return c1;
  if (i == c1) return c0;
  return i;
}
static int tcSwapAB(int i) {
  if (i == 1) return 2;
  if (i == 2) return 1;
  if (4 <= i && i < 6) return i + 2;
  if (6 <= i && i < 8) return i - 2;
  if (10 <= i && i < 14) return i + 4;
  if (14 <= i && i < 18) return i - 4;
  return i;
}
static int tcSwapBC(int i) {
  if (i == 2) return 3;
  if (i == 3) return 2;
  if (6 <= i && i < 8) return i + 2;
  if (8 <= i && i < 10) return i - 2;
  if (14 <= i && i < 18) return i + 4;
  if (18 <= i && i < 22) return i - 4;
  return i;
}
static int tcLeafAut(int code, int i) {
  if ((code >> 0) & 1) i = tcSwapSub(0, i);
  if ((code >> 1) & 1) i = tcSwapLeaves(4, i);
  if ((code >> 2) & 1) i = tcSwapLeaves(5, i);
  if ((code >> 3) & 1) i = tcSwapSub(1, i);
  if ((code >> 4) & 1) i = tcSwapLeaves(6, i);
  if ((code >> 5) & 1) i = tcSwapLeaves(7, i);
  if ((code >> 6) & 1) i = tcSwapSub(2, i);
  if ((code >> 7) & 1) i = tcSwapLeaves(8, i);
  if ((code >> 8) & 1) i = tcSwapLeaves(9, i);
  return i;
}
static int tcBranchPerm(int p, int i) {
  switch (p % 6) {
    case 0: return i;
    case 1: return tcSwapAB(i);
    case 2: return tcSwapBC(i);
    case 3: return tcSwapAB(tcSwapBC(i));
    case 4: return tcSwapBC(tcSwapAB(i));
    default: return tcSwapAB(tcSwapBC(tcSwapAB(i)));
  }
}
static int tcFullAut(int code, int i) {
  return tcBranchPerm(code / 512, tcLeafAut(code % 512, i));
}

static bool buildTreeChart(int nVerts, const vector<pair<int, int>>& near,
                           const vector<pair<int, int>>& hor, const vector<pair<int, int>>& folds,
                           vector<pair<int, int>>& E, vector<int>& branch) {
  E.clear();
  for (int i = 1; i <= 3; i++) E.push_back({0, i});
  for (int i = 4; i <= 9; i++) E.push_back({1 + (i - 4) / 2, i});
  for (int i = 10; i <= 21; i++) E.push_back({4 + (i - 10) / 2, i});
  int exc[22]{}, hdeg[22]{}, fdeg[22]{};
  for (auto [l, d] : near) exc[l] += d;
  for (auto [a, b] : hor) { E.push_back({a, b}); hdeg[a]++; hdeg[b]++; }
  for (int l = 10; l < 22; l++) if (hdeg[l] + fdeg[l] > 2 + exc[l]) return false;
  for (auto [u, v] : folds) { fdeg[u]++; fdeg[v]++; }
  int cap[22]{}, sum = 0;
  for (int l = 10; l < 22; l++) {
    if (hdeg[l] + fdeg[l] > 2 + exc[l]) return false;
    cap[l] = 2 + exc[l] - hdeg[l] - fdeg[l];
    sum += cap[l];
  }
  if (22 + (int)folds.size() + sum != nVerts) return false;
  branch.assign(nVerts, 0);
  int v = 22;
  for (auto [u, w] : folds) {
    E.push_back({u, v}); E.push_back({w, v});
    branch[v] = (u - 10) / 4 + 1;
    v++;
  }
  for (int l = 10; l < 22; l++) for (int j = 0; j < cap[l]; j++) {
    E.push_back({l, v});
    branch[v] = (l - 10) / 4 + 1;
    v++;
  }
  assert(v == nVerts);
  return true;
}

static bool buildMergedChart(int nVerts, const vector<pair<int, int>>& near,
                             const vector<pair<int, int>>& hor, const vector<pair<int, int>>& folds,
                             vector<pair<int, int>>& E) {
  E.clear();
  for (int i = 1; i <= 3; i++) E.push_back({0, i});
  for (int i = 4; i <= 9; i++) E.push_back({1 + (i - 4) / 2, i});
  int leaf[12] = {10, 11, 12, 13, 10, 14, 15, 16, 17, 18, 19, 20};
  for (int i = 0; i < 12; i++) E.push_back({4 + i / 2, leaf[i]});
  int exc[21]{}, hdeg[21]{}, fdeg[21]{};
  for (auto [l, d] : near) exc[l] += d;
  for (auto [a, b] : hor) { E.push_back({a, b}); hdeg[a]++; hdeg[b]++; }
  for (auto [u, v] : folds) { fdeg[u]++; fdeg[v]++; }
  int cap[21]{}, sum = 0;
  for (int l = 10; l < 21; l++) {
    int baseCap = (l == 10 ? 1 : 2) + exc[l];
    if (hdeg[l] + fdeg[l] > baseCap) return false;
    cap[l] = baseCap - hdeg[l] - fdeg[l];
    sum += cap[l];
  }
  if (21 + (int)folds.size() + sum != nVerts) return false;
  int v = 21;
  for (auto [u, w] : folds) { E.push_back({u, v}); E.push_back({w, v}); v++; }
  for (int l = 10; l < 21; l++) for (int j = 0; j < cap[l]; j++) E.push_back({l, v++});
  assert(v == nVerts);
  return true;
}

static string pairListLit(const vector<pair<int, int>>& xs) {
  string s = "[";
  for (size_t k = 0; k < xs.size(); k++) {
    if (k) s += ", ";
    s += "(" + to_string(xs[k].first) + ", " + to_string(xs[k].second) + ")";
  }
  return s + "]";
}

// Emit concrete two-hub refutation `Refuted n [(p, D1), (q, D2)] initExpr` (zero mentions needed).
static void emitConcreteTwoHub(string& out, const string& tag, int nVerts,
                               int p, int D1, int q, int D2, const string& initExpr, int rt) {
  string ex = "[(" + to_string(p) + ", " + to_string(D1) + "), (" + to_string(q) + ", " + to_string(D2) + ")]";
  int np = (int)pieces.size();
  auto rList = [&](int k) {
    string t = "[";
    for (int j = 0; j < k; j++) { if (j) t += ", "; t += stateLit(pieces[j].second); }
    return t + "]";
  };
  for (int k = 0; k < np; k++) {
    string pcStr; emitTerm(pcStr, pieces[k].first);
    string st = stateLit(pieces[k].second);
    out += "noncomputable def " + tag + "_c" + to_string(k) + " : Cert :=\n  " + pcStr + "\n\n";
    out += "theorem " + tag + "_chk" + to_string(k) + " : check " + to_string(nVerts) + " " + rList(k) +
           " " + ex + " " + tag + "_c" + to_string(k) + " " + st + ".1 " + st + ".2.1 " + st + ".2.2 = true := by decide +kernel\n\n";
  }
  string rtStr; emitTerm(rtStr, rt);
  out += "noncomputable def " + tag + "_c : Cert :=\n  " + rtStr + "\n\n";
  out += "theorem " + tag + "_chk : check " + to_string(nVerts) + " " + rList(np) + " " + ex + " " + tag +
         "_c " + initExpr + ".1 " + initExpr + ".2.1 " + initExpr + ".2.2 = true := by decide +kernel\n\n";
  out += "theorem " + tag + " : Refuted " + to_string(nVerts) + " " + ex + " " + initExpr + " := by\n";
  for (int k = 0; k < np; k++) {
    string hr = "refuted_nil";
    for (int j = k - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
    out += "  have hp" + to_string(k) + " : Refuted " + to_string(nVerts) + " " + ex + " " + stateLit(pieces[k].second) + " :=\n";
    out += "    check_sound (R := " + rList(k) + ") " + hr + " " + tag + "_c" + to_string(k) +
           " _ _ _ " + tag + "_chk" + to_string(k) + "\n";
  }
  string hr = "refuted_nil";
  for (int j = np - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
  out += "  exact check_sound (R := " + rList(np) + ") " + hr + " " + tag + "_c _ _ _ " + tag + "_chk\n\n";
}

// Emit universal two-hub refutation from an all-cubic (`ex = []`) check.
// Mode: fixedFirst (p0 fixed, q in hubSetExpr), fixedSecond (p in hubSetExpr, q0 fixed),
// or bothFree (p in hubSetExpr, q in hubSetExpr).
static void emitTwoHubUniversal(string& out, const string& tag, int nVerts,
                                int D1, int D2, const string& initExpr,
                                const string& hubSetExpr, int mode, int fixedV, int rt) {
  // mode: 0 = bothFree (p, q in hubSetExpr), 1 = fixedFirst (p = fixedV, q in hubSetExpr),
  //       2 = fixedSecond (p in hubSetExpr, q = fixedV)
  int np = (int)pieces.size();
  auto rList = [&](int k) {
    string t = "[";
    for (int j = 0; j < k; j++) { if (j) t += ", "; t += stateLit(pieces[j].second); }
    return t + "]";
  };
  auto emitNM = [&](const string& cName, const string& suf) {
    if (mode == 0) {
      out += "theorem " + tag + "_nm" + suf + " : ((" + hubSetExpr + ").all fun p => !mentions " +
             cName + " p) = true := by decide +kernel\n\n";
    } else {
      out += "theorem " + tag + "_nmf" + suf + " : mentions " + cName + " " + to_string(fixedV) +
             " = false := by decide +kernel\n";
      out += "theorem " + tag + "_nm" + suf + " : ((" + hubSetExpr + ").all fun u => !mentions " +
             cName + " u) = true := by decide +kernel\n\n";
    }
  };
  for (int k = 0; k < np; k++) {
    string pcStr; emitTerm(pcStr, pieces[k].first);
    string st = stateLit(pieces[k].second);
    string cName = tag + "_c" + to_string(k);
    out += "noncomputable def " + cName + " : Cert :=\n  " + pcStr + "\n\n";
    out += "theorem " + tag + "_chk" + to_string(k) + " : check " + to_string(nVerts) + " " + rList(k) +
           " [] " + cName + " " + st + ".1 " + st + ".2.1 " + st + ".2.2 = true := by decide +kernel\n";
    emitNM(cName, to_string(k));
  }
  string rtStr; emitTerm(rtStr, rt);
  out += "noncomputable def " + tag + "_c : Cert :=\n  " + rtStr + "\n\n";
  out += "theorem " + tag + "_chk : check " + to_string(nVerts) + " " + rList(np) + " [] " + tag +
         "_c " + initExpr + ".1 " + initExpr + ".2.1 " + initExpr + ".2.2 = true := by decide +kernel\n";
  emitNM(tag + "_c", "");

  string exStr, sig;
  if (mode == 0) {
    exStr = "[(p, " + to_string(D1) + "), (q, " + to_string(D2) + ")]";
    sig = "theorem " + tag + " (p q : ℕ) (hp : p ∈ " + hubSetExpr + ") (hq : q ∈ " + hubSetExpr + ") :\n";
  } else if (mode == 1) {
    exStr = "[(" + to_string(fixedV) + ", " + to_string(D1) + "), (q, " + to_string(D2) + ")]";
    sig = "theorem " + tag + " (q : ℕ) (hq : q ∈ " + hubSetExpr + ") :\n";
  } else {
    exStr = "[(p, " + to_string(D1) + "), (" + to_string(fixedV) + ", " + to_string(D2) + ")]";
    sig = "theorem " + tag + " (p : ℕ) (hp : p ∈ " + hubSetExpr + ") :\n";
  }
  out += sig + "    Refuted " + to_string(nVerts) + " " + exStr + " " + initExpr + " := by\n";
  auto hmPair = [&](const string& suf) -> pair<string, string> {
    if (mode == 0) {
      return {"(by simpa using List.all_eq_true.mp " + tag + "_nm" + suf + " p hp)",
              "(by simpa using List.all_eq_true.mp " + tag + "_nm" + suf + " q hq)"};
    } else if (mode == 1) {
      return {tag + "_nmf" + suf, "(by simpa using List.all_eq_true.mp " + tag + "_nm" + suf + " q hq)"};
    } else {
      return {"(by simpa using List.all_eq_true.mp " + tag + "_nm" + suf + " p hp)", tag + "_nmf" + suf};
    }
  };
  for (int k = 0; k < np; k++) {
    string hr = "refuted_nil";
    for (int j = k - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
    auto [hm1, hm2] = hmPair(to_string(k));
    out += "  have hp" + to_string(k) + " : Refuted " + to_string(nVerts) + " " + exStr + " " + stateLit(pieces[k].second) + " :=\n";
    out += "    check_sound (R := " + rList(k) + ") " + hr + " " + tag + "_c" + to_string(k) +
           " _ _ _ (check_two_of_nil _ _ _ " + hm1 + " " + hm2 + " " + tag + "_chk" + to_string(k) + ")\n";
  }
  string hr = "refuted_nil";
  for (int j = np - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
  auto [hm1, hm2] = hmPair("");
  out += "  exact check_sound (R := " + rList(np) + ") " + hr + " " + tag + "_c _ _ _ (check_two_of_nil _ _ _ " +
         hm1 + " " + hm2 + " " + tag + "_chk)\n\n";
}

static void writeFile(const string& path, const string& s) {
  if (FILE* rf = fopen(path.c_str(), "rb")) {
    fseek(rf, 0, SEEK_END);
    long sz = ftell(rf);
    if (sz == (long)s.size()) {
      fseek(rf, 0, SEEK_SET);
      string cur((size_t)sz, '\0');
      if (fread(cur.data(), 1, (size_t)sz, rf) == (size_t)sz && cur == s) {
        fclose(rf);
        return;
      }
    }
    fclose(rf);
  }
  FILE* f = fopen(path.c_str(), "w");
  if (!f) { perror(path.c_str()); exit(1); }
  fwrite(s.data(), 1, s.size(), f);
  fclose(f);
}

static void runUM45(const string& outdir) {
  string out = "import MathProofs.ErdosGyarfas.DiameterFour.TreeChart\n"
               "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
               "/-!\n# Kernel-checked hub-independent certificates for `MixedHub45`\n\n"
               "Generated by `certgen.cpp U-M45`; do not edit by hand.\n-/\n\n"
               "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub45.Certs\n\n"
               "open Completion TreeChart\n\n";
  long long totalNodes = 0;
  struct Spec {
    const char* name;
    vector<pair<int, int>> near, hor, folds;
    int ignBranch; // 1, 2, 3 or -1
    int mode;      // 0 bothFree, 1 fixedFirst, 2 fixedSecond, 3 concrete
    int p0, q0;
  };
  vector<Spec> specs = {
    {"refuted_t0", {}, {}, {{18, 20}}, 3, 0, 0, 0},
    {"refuted_t1", {{18, 1}}, {{10, 18}}, {}, 2, 1, 18, 0},
    {"refuted_t2_18_20", {{18, 2}}, {{10, 18}}, {{18, 20}}, 2, 2, 0, 18},
    {"refuted_t2_19_20", {{18, 2}}, {{10, 18}}, {{19, 20}}, 2, 2, 0, 18},
    {"refuted_t3_19", {{18, 1}, {19, 2}}, {{10, 18}, {14, 19}}, {}, -1, 3, 18, 19},
    {"refuted_t3_20", {{18, 1}, {20, 2}}, {{10, 18}, {14, 20}}, {}, -1, 3, 18, 20},
  };
  for (auto& sp : specs) {
    vector<pair<int, int>> E; vector<int> br;
    bool ok = buildTreeChart(45, sp.near, sp.hor, sp.folds, E, br);
    assert(ok);
    U ign = 0;
    if (sp.ignBranch > 0) for (int v = 22; v < 45; v++) if (br[v] == sp.ignBranch) ign |= bit(v);
    int nc = 0;
    string eExpr = "(TreeChart.E " + pairListLit(sp.near) + " " + pairListLit(sp.hor) + " " + pairListLit(sp.folds) + ")";
    string initExpr = "(init 45 " + eExpr + " cl 0 0)";
    if (sp.mode == 3) {
      int rt = solveUniversalChart(45, E, 22, 0, 0, {{sp.p0, 4}, {sp.q0, 5}}, 0, nc);
      totalNodes += nc;
      emitConcreteTwoHub(out, sp.name, 45, sp.p0, 4, sp.q0, 5, initExpr, rt);
    } else {
      int rt = solveUniversalChart(45, E, 22, 0, 0, {}, ign, nc);
      totalNodes += nc;
      string hubSet = "(branchRim 45 " + pairListLit(sp.near) + " " + pairListLit(sp.hor) + " " +
                      pairListLit(sp.folds) + " " + to_string(sp.ignBranch) + ")";
      int fv = (sp.mode == 1 ? sp.p0 : sp.q0);
      emitTwoHubUniversal(out, sp.name, 45, 4, 5, initExpr, hubSet, sp.mode, fv, rt);
    }
    fprintf(stderr, "U-M45 %-18s: %d nodes\n", sp.name, nc);
  }
  out += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub45.Certs\n";
  writeFile(outdir + "/Certs.lean", out);
  fprintf(stderr, "U-M45 total: %lld nodes\n", totalNodes);
}

static void runUT42(const string& outdir) {
  long long totalNodes = 0;
  vector<pair<int, int>> allHor, validFolds;
  for (int i = 10; i < 22; i++) for (int j = i + 1; j < 22; j++) {
    allHor.push_back({i, j});
    if ((i - 10) / 4 == (j - 10) / 4 && (i - 10) / 2 != (j - 10) / 2) validFolds.push_back({i, j});
  }
  auto mapEdge = [](int code, pair<int, int> e) -> pair<int, int> {
    return minmax(tcFullAut(code, e.first), tcFullAut(code, e.second));
  };
  auto mapList = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mapEdge(code, e));
    sort(r.begin(), r.end());
    return r;
  };

  // --- 1. CertsT0.lean ---
  vector<pair<int, int>> orbs1h2f;
  vector<pair<pair<int, int>, pair<int, int>>> orbs2h0f;
  // Precompute (code, repIdx) lookup tables for Normalize.lean
  map<pair<int, int>, pair<int, int>> tbl1h2f;
  map<tuple<int, int, int, int>, pair<int, int>> tbl2h0f;
  {
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.TreeChart\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.MergedChart\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked hub-independent certificates for `TwoDegreeFour42` (`t = 0`)\n\n"
                 "Generated by `certgen.cpp U-T42`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT0\n\n"
                 "open Completion TreeChart MergedChart\n\n";
    // m0: merged tree, no hor, no folds
    {
      vector<pair<int, int>> E;
      bool ok = buildMergedChart(42, {}, {}, {}, E);
      assert(ok);
      U ign = 0; for (int v = 21; v < 42; v++) ign |= bit(v);
      int nc = 0;
      int rt = solveUniversalChart(42, E, 21, 0, 0, {}, ign, nc);
      totalNodes += nc;
      out += "def mRim : List ℕ := (List.range 21).map (· + 21)\n\n";
      emitTwoHubUniversal(out, "refuted_m0", 42, 4, 4, "(init 42 (MergedChart.E [] [] []) mcl 0 0)",
                          "mRim", 0, 0, rt);
      fprintf(stderr, "U-T42 m0: %d nodes\n", nc);
    }
    // 1h2f: folds [(10,12),(14,16)], 1 hor
    {
      const vector<pair<int, int>> f2 = {{10, 12}, {14, 16}};
      vector<int> stab;
      for (int c = 0; c < 3072; c++) if (mapList(c, f2) == f2) stab.push_back(c);
      for (auto e : allHor) {
        if (tbl1h2f.count(e)) continue;
        int repIdx = (int)orbs1h2f.size();
        orbs1h2f.push_back(e);
        for (int c : stab) {
          auto img = mapEdge(c, e);
          if (!tbl1h2f.count(img)) tbl1h2f[img] = {c, repIdx};
        }
      }
      U ignAll = 0; for (int v = 22; v < 42; v++) ignAll |= bit(v);
      long long sNodes = 0;
      for (size_t k = 0; k < orbs1h2f.size(); k++) {
        auto [a, b] = orbs1h2f[k];
        vector<pair<int, int>> E; vector<int> br;
        bool ok = buildTreeChart(42, {}, {{a, b}}, f2, E, br);
        assert(ok);
        int nc = 0;
        int rt = solveUniversalChart(42, E, 22, 0, 0, {}, ignAll, nc);
        sNodes += nc; totalNodes += nc;
        string tag = "ref_1h2f_" + to_string(a) + "_" + to_string(b);
        string initExpr = "(init 42 (TreeChart.E [] [(" + to_string(a) + ", " + to_string(b) + ")] [(10, 12), (14, 16)]) cl 0 0)";
        emitTwoHubUniversal(out, tag, 42, 4, 4, initExpr, "(allRim 42)", 0, 0, rt);
      }
      out += "def orbits1h2f : List (ℕ × ℕ) := " + pairListLit(orbs1h2f) + "\n\n";
      out += "theorem refuted_1h2f (e : ℕ × ℕ) (he : e ∈ orbits1h2f) (p q : ℕ)\n"
             "    (hp : p ∈ allRim 42) (hq : q ∈ allRim 42) :\n"
             "    Refuted 42 [(p, 4), (q, 4)] (init 42 (TreeChart.E [] [e] [(10, 12), (14, 16)]) cl 0 0) := by\n"
             "  simp only [orbits1h2f, List.mem_cons, List.not_mem_nil, or_false] at he\n"
             "  rcases he with";
      for (size_t k = 0; k < orbs1h2f.size(); k++) out += (k ? " | rfl" : " rfl");
      out += "\n  exacts [\n";
      for (size_t k = 0; k < orbs1h2f.size(); k++) {
        auto [a, b] = orbs1h2f[k];
        out += "    ref_1h2f_" + to_string(a) + "_" + to_string(b) + " p q hp hq" +
               (k + 1 < orbs1h2f.size() ? ",\n" : "]\n\n");
      }
      fprintf(stderr, "U-T42 1h2f: %zu orbits, %lld nodes\n", orbs1h2f.size(), sNodes);
    }
    // 2h0f: 2 hor, 0 folds
    {
      set<vector<pair<int, int>>> seen;
      for (size_t i = 0; i < allHor.size(); i++) for (size_t j = i + 1; j < allHor.size(); j++) {
        vector<pair<int, int>> es = {allHor[i], allHor[j]};
        if (seen.count(es)) continue;
        int repIdx = (int)orbs2h0f.size();
        orbs2h0f.push_back({allHor[i], allHor[j]});
        for (int c = 0; c < 3072; c++) {
          auto img = mapList(c, es);
          seen.insert(img);
          // record for canonical first edges (10,11), (10,12), (10,14)
          pair<int, int> x0 = img[0], x1 = img[1];
          for (auto canon : vector<pair<int, int>>{{10, 11}, {10, 12}, {10, 14}}) {
            if (x0 == canon) {
              auto key = make_tuple(canon.first, canon.second, x1.first, x1.second);
              if (!tbl2h0f.count(key)) tbl2h0f[key] = {c, repIdx};
            } else if (x1 == canon) {
              auto key = make_tuple(canon.first, canon.second, x0.first, x0.second);
              if (!tbl2h0f.count(key)) tbl2h0f[key] = {c, repIdx};
            }
          }
        }
      }
      U ignAll = 0; for (int v = 22; v < 42; v++) ignAll |= bit(v);
      long long sNodes = 0;
      for (size_t k = 0; k < orbs2h0f.size(); k++) {
        auto [e1, e2] = orbs2h0f[k];
        vector<pair<int, int>> E; vector<int> br;
        bool ok = buildTreeChart(42, {}, {e1, e2}, {}, E, br);
        assert(ok);
        int nc = 0;
        int rt = solveUniversalChart(42, E, 22, 0, 0, {}, ignAll, nc);
        sNodes += nc; totalNodes += nc;
        string tag = "ref_2h0f_" + to_string(e1.first) + "_" + to_string(e1.second) + "_" +
                     to_string(e2.first) + "_" + to_string(e2.second);
        string initExpr = "(init 42 (TreeChart.E [] " + pairListLit({e1, e2}) + " []) cl 0 0)";
        emitTwoHubUniversal(out, tag, 42, 4, 4, initExpr, "(allRim 42)", 0, 0, rt);
      }
      out += "def orbits2h0f : List ((ℕ × ℕ) × (ℕ × ℕ)) := [\n";
      for (size_t k = 0; k < orbs2h0f.size(); k++) {
        auto [e1, e2] = orbs2h0f[k];
        out += "  ((" + to_string(e1.first) + ", " + to_string(e1.second) + "), (" +
               to_string(e2.first) + ", " + to_string(e2.second) + "))";
        out += (k + 1 < orbs2h0f.size()) ? ",\n" : "]\n\n";
      }
      out += "theorem refuted_2h0f (es : (ℕ × ℕ) × (ℕ × ℕ)) (hes : es ∈ orbits2h0f) (p q : ℕ)\n"
             "    (hp : p ∈ allRim 42) (hq : q ∈ allRim 42) :\n"
             "    Refuted 42 [(p, 4), (q, 4)] (init 42 (TreeChart.E [] [es.1, es.2] []) cl 0 0) := by\n"
             "  simp only [orbits2h0f, List.mem_cons, List.not_mem_nil, or_false] at hes\n"
             "  rcases hes with";
      for (size_t k = 0; k < orbs2h0f.size(); k++) out += (k ? " | rfl" : " rfl");
      out += "\n  exacts [\n";
      for (size_t k = 0; k < orbs2h0f.size(); k++) {
        auto [e1, e2] = orbs2h0f[k];
        out += "    ref_2h0f_" + to_string(e1.first) + "_" + to_string(e1.second) + "_" +
               to_string(e2.first) + "_" + to_string(e2.second) + " p q hp hq" +
               (k + 1 < orbs2h0f.size() ? ",\n" : "]\n\n");
      }
      fprintf(stderr, "U-T42 2h0f: %zu orbits, %lld nodes\n", orbs2h0f.size(), sNodes);
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT0\n";
    writeFile(outdir + "/CertsT0.lean", out);
  }

  // --- 2. CertsMixed.lean (b3 = 1, t > 0) ---
  {
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MergedChart\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for `TwoDegreeFour42` (`b₃ = 1, t > 0`)\n\n"
                 "Generated by `certgen.cpp U-T42`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsMixed\n\n"
                 "open Completion MergedChart\n\n";
    long long sNodes = 0;
    // t=1: near=[(17,1)], hor=[], fold in {(11,12), (17,19), (18,19)}, hubs=(17, 22)
    for (auto f : vector<pair<int, int>>{{11, 12}, {17, 19}, {18, 19}}) {
      vector<pair<int, int>> E;
      bool ok = buildMergedChart(42, {{17, 1}}, {}, {f}, E);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChart(42, E, 21, 0, 0, {{17, 4}, {22, 4}}, 0, nc);
      sNodes += nc; totalNodes += nc;
      string tag = "refuted_m1_" + to_string(f.first) + "_" + to_string(f.second);
      string initExpr = "(init 42 (MergedChart.E [(17, 1)] [] [(" + to_string(f.first) + ", " + to_string(f.second) + ")]) mcl 0 0)";
      emitConcreteTwoHub(out, tag, 42, 17, 4, 22, 4, initExpr, rt);
    }
    // t=2: near=[(17,1),(hb,1)], hor=[(10,17)], folds=[], hb in {18, 19}
    for (int hb : {18, 19}) {
      vector<pair<int, int>> E;
      bool ok = buildMergedChart(42, {{17, 1}, {hb, 1}}, {{10, 17}}, {}, E);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChart(42, E, 21, 0, 0, {{17, 4}, {hb, 4}}, 0, nc);
      sNodes += nc; totalNodes += nc;
      string tag = "refuted_m2_" + to_string(hb);
      string initExpr = "(init 42 (MergedChart.E [(17, 1), (" + to_string(hb) + ", 1)] [(10, 17)] []) mcl 0 0)";
      emitConcreteTwoHub(out, tag, 42, 17, 4, hb, 4, initExpr, rt);
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsMixed\n";
    writeFile(outdir + "/CertsMixed.lean", out);
    fprintf(stderr, "U-T42 mixed: 5 charts, %lld nodes\n", sNodes);
  }

  // --- 3. CertsT1_00/01/CertsT1.lean (b3 = 0, t = 1) ---
  struct T1Orb { vector<pair<int, int>> hor, folds; };
  vector<T1Orb> orbsT1;
  map<pair<pair<int, int>, pair<int, int>>, pair<int, int>> tblT1_2h1f;
  map<tuple<int, int, int>, pair<int, int>> tblT1_1h3f;
  {
    // Stabilizer of h=18 preserving branches 1, 2, 3: {code < 512 | leafAut code 18 = 18} (128 elts)
    vector<int> stab1;
    for (int c = 0; c < 512; c++) if (tcFullAut(c, 18) == 18) stab1.push_back(c);
    assert(stab1.size() == 128);
    set<pair<vector<pair<int, int>>, vector<pair<int, int>>>> seen1;
    auto isFeasT1 = [&](const vector<pair<int, int>>& hor, const vector<pair<int, int>>& folds) {
      vector<pair<int, int>> E; vector<int> br;
      return buildTreeChart(42, {{18, 1}}, hor, folds, E, br);
    };
    // (a3, b4) = (2, 1): hor = {(14,18), v}, folds = {p}
    for (auto v : allHor) if (v != pair<int, int>{14, 18}) {
      for (auto p : validFolds) {
        vector<pair<int, int>> hor = {{14, 18}, v}; sort(hor.begin(), hor.end());
        vector<pair<int, int>> folds = {p};
        if (!isFeasT1(hor, folds)) continue;
        if (seen1.count({hor, folds})) continue;
        int repIdx = (int)orbsT1.size();
        orbsT1.push_back({hor, folds});
        for (int c : stab1) {
          auto ih = mapList(c, hor), ifd = mapList(c, folds);
          seen1.insert({ih, ifd});
          if (ih[0] == pair<int, int>{14, 18}) {
            auto key = make_pair(ih[1], ifd[0]);
            if (!tblT1_2h1f.count(key)) tblT1_2h1f[key] = {c, repIdx};
          } else if (ih[1] == pair<int, int>{14, 18}) {
            auto key = make_pair(ih[0], ifd[0]);
            if (!tblT1_2h1f.count(key)) tblT1_2h1f[key] = {c, repIdx};
          }
        }
      }
    }
    // (a3, b4) = (1, 3): hor = {(14,18)}, folds = {f0, f1, f2}
    for (int i = 0; i < (int)validFolds.size(); i++)
      for (int j = i + 1; j < (int)validFolds.size(); j++)
        for (int k = j + 1; k < (int)validFolds.size(); k++) {
          vector<pair<int, int>> hor = {{14, 18}};
          vector<pair<int, int>> folds = {validFolds[i], validFolds[j], validFolds[k]};
          if (!isFeasT1(hor, folds)) continue;
          if (seen1.count({hor, folds})) continue;
          int repIdx = (int)orbsT1.size();
          orbsT1.push_back({hor, folds});
          for (int c : stab1) {
            auto ih = mapList(c, hor), ifd = mapList(c, folds);
            seen1.insert({ih, ifd});
            if (ih[0] == pair<int, int>{14, 18}) {
              int i0 = (int)(find(validFolds.begin(), validFolds.end(), ifd[0]) - validFolds.begin());
              int i1 = (int)(find(validFolds.begin(), validFolds.end(), ifd[1]) - validFolds.begin());
              int i2 = (int)(find(validFolds.begin(), validFolds.end(), ifd[2]) - validFolds.begin());
              auto key = make_tuple(i0, i1, i2);
              if (!tblT1_1h3f.count(key)) tblT1_1h3f[key] = {c, repIdx};
            }
          }
        }
    size_t half = (orbsT1.size() + 1) / 2;
    long long sNodes = 0;
    for (int part = 0; part < 2; part++) {
      size_t lo = part == 0 ? 0 : half, hi = part == 0 ? half : orbsT1.size();
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.TreeChart\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                   "/-!\n# Kernel-checked certificates for `TwoDegreeFour42` (`b₃ = 0, t = 1`, part " +
                   to_string(part) + ")\n\nGenerated by `certgen.cpp U-T42`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT1\n\n"
                   "open Completion TreeChart\n\n";
      for (size_t idx = lo; idx < hi; idx++) {
        vector<pair<int, int>> E; vector<int> br;
        bool ok = buildTreeChart(42, {{18, 1}}, orbsT1[idx].hor, orbsT1[idx].folds, E, br);
        assert(ok);
        U ign = 0; for (int v = 22; v < 42; v++) if (br[v] == 1) ign |= bit(v);
        int nc = 0;
        int rt = solveUniversalChart(42, E, 22, 0, 0, {}, ign, nc);
        sNodes += nc; totalNodes += nc;
        string hLit = pairListLit(orbsT1[idx].hor), fLit = pairListLit(orbsT1[idx].folds);
        string initExpr = "(init 42 (TreeChart.E [(18, 1)] " + hLit + " " + fLit + ") cl 0 0)";
        string hubSet = "(branchRim 42 [(18, 1)] " + hLit + " " + fLit + " 1)";
        emitTwoHubUniversal(out, "ref_" + to_string(idx), 42, 4, 4, initExpr, hubSet, 1, 18, rt);
      }
      out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT1\n";
      writeFile(outdir + "/CertsT1_0" + to_string(part) + ".lean", out);
    }
    // Assembly CertsT1.lean (split into two halves so `simp` stays well below default `maxRecDepth`)
    {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT1_00\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT1_01\n\n"
                   "/-!\n# Assembly of all `TwoDegreeFour42` (`b₃ = 0, t = 1`) orbit certificates\n\n"
                   "Generated by `certgen.cpp U-T42`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT1\n\n"
                   "open Completion TreeChart\n\n";
      for (int part = 0; part < 2; part++) {
        size_t lo = part == 0 ? 0 : half, hi = part == 0 ? half : orbsT1.size();
        out += "def orbitsT1_" + to_string(part) + " : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [\n";
        for (size_t k = lo; k < hi; k++) {
          out += "  (" + pairListLit(orbsT1[k].hor) + ", " + pairListLit(orbsT1[k].folds) + ")";
          out += (k + 1 < hi) ? ",\n" : "]\n\n";
        }
        out += "private theorem refuted_" + to_string(part) +
               " (hor folds : List (ℕ × ℕ)) (hmem : (hor, folds) ∈ orbitsT1_" + to_string(part) + ")\n"
               "    (q : ℕ) (hq : q ∈ branchRim 42 [(18, 1)] hor folds 1) :\n"
               "    Refuted 42 [(18, 4), (q, 4)] (init 42 (TreeChart.E [(18, 1)] hor folds) cl 0 0) := by\n"
               "  simp only [orbitsT1_" + to_string(part) + ", List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem\n"
               "  rcases hmem with";
        for (size_t k = lo; k < hi; k++) out += (k > lo ? " |\n    ⟨rfl, rfl⟩" : " ⟨rfl, rfl⟩");
        out += "\n  exacts [\n";
        for (size_t k = lo; k < hi; k++) {
          out += "    ref_" + to_string(k) + " q hq" + (k + 1 < hi ? ",\n" : "]\n\n");
        }
      }
      out += "def orbitsT1 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := orbitsT1_0 ++ orbitsT1_1\n\n"
             "theorem refuted (hor folds : List (ℕ × ℕ)) (hmem : (hor, folds) ∈ orbitsT1)\n"
             "    (q : ℕ) (hq : q ∈ branchRim 42 [(18, 1)] hor folds 1) :\n"
             "    Refuted 42 [(18, 4), (q, 4)] (init 42 (TreeChart.E [(18, 1)] hor folds) cl 0 0) := by\n"
             "  rcases List.mem_append.mp hmem with h | h\n"
             "  · exact refuted_0 hor folds h q hq\n"
             "  · exact refuted_1 hor folds h q hq\n\n"
             "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT1\n";
      writeFile(outdir + "/CertsT1.lean", out);
    }
    fprintf(stderr, "U-T42 t1: %zu orbits, %lld nodes\n", orbsT1.size(), sNodes);
  }

  // --- 4. CertsT2.lean (b3 = 0, t = 2) ---
  struct T2Orb { int hb; vector<pair<int, int>> hor, folds; };
  vector<T2Orb> orbsT2;
  map<pair<int, pair<int, int>>, pair<int, int>> tblT2_3h0f;
  map<tuple<int, int, int>, pair<int, int>> tblT2_2h2f;
  {
    auto isFeasT2 = [&](int hb, const vector<pair<int, int>>& hor, const vector<pair<int, int>>& folds) {
      vector<pair<int, int>> E; vector<int> br;
      return buildTreeChart(42, {{18, 1}, {hb, 1}}, hor, folds, E, br);
    };
    set<tuple<int, vector<pair<int, int>>, vector<pair<int, int>>>> seen2;
    auto stabOf = [&](int hb) {
      vector<int> st;
      for (int c = 0; c < 1024; c++) {
        int a = tcFullAut(c, 18), b = tcFullAut(c, hb);
        if ((a == 18 && b == hb) || (a == hb && b == 18)) st.push_back(c);
      }
      return st;
    };
    // (3, 0)
    for (int hb : {19, 20}) {
      auto st = stabOf(hb);
      for (auto v : allHor) {
        if (v == pair<int, int>{10, 18} || v == pair<int, int>{14, hb} || v == pair<int, int>{18, hb}) continue;
        vector<pair<int, int>> hor = {{10, 18}, {14, hb}, v}; sort(hor.begin(), hor.end());
        vector<pair<int, int>> folds = {};
        if (!isFeasT2(hb, hor, folds)) continue;
        if (seen2.count({hb, hor, folds})) continue;
        int repIdx = (int)orbsT2.size();
        orbsT2.push_back({hb, hor, folds});
        for (int c : st) {
          auto ih = mapList(c, hor);
          seen2.insert({hb, ih, folds});
          // check if ih contains (10,18) and (14,hb)
          auto it1 = find(ih.begin(), ih.end(), pair<int, int>{10, 18});
          auto it2 = find(ih.begin(), ih.end(), pair<int, int>{14, hb});
          if (it1 != ih.end() && it2 != ih.end()) {
            for (auto e : ih) if (e != pair<int, int>{10, 18} && e != pair<int, int>{14, hb}) {
              auto key = make_pair(hb, e);
              if (!tblT2_3h0f.count(key)) tblT2_3h0f[key] = {c, repIdx};
            }
          }
        }
      }
    }
    // (2, 2)
    for (int hb : {19, 20}) {
      auto st = stabOf(hb);
      for (int i = 0; i < (int)validFolds.size(); i++)
        for (int j = i + 1; j < (int)validFolds.size(); j++) {
          vector<pair<int, int>> hor = {{10, 18}, {14, hb}}; sort(hor.begin(), hor.end());
          vector<pair<int, int>> folds = {validFolds[i], validFolds[j]};
          if (!isFeasT2(hb, hor, folds)) continue;
          if (seen2.count({hb, hor, folds})) continue;
          int repIdx = (int)orbsT2.size();
          orbsT2.push_back({hb, hor, folds});
          for (int c : st) {
            auto ih = mapList(c, hor), ifd = mapList(c, folds);
            seen2.insert({hb, ih, ifd});
            if (ih == hor) {
              int i0 = (int)(find(validFolds.begin(), validFolds.end(), ifd[0]) - validFolds.begin());
              int i1 = (int)(find(validFolds.begin(), validFolds.end(), ifd[1]) - validFolds.begin());
              auto key = make_tuple(hb, i0, i1);
              if (!tblT2_2h2f.count(key)) tblT2_2h2f[key] = {c, repIdx};
            }
          }
        }
    }
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.TreeChart\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for `TwoDegreeFour42` (`b₃ = 0, t = 2`)\n\n"
                 "Generated by `certgen.cpp U-T42`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT2\n\n"
                 "open Completion TreeChart\n\n";
    long long sNodes = 0;
    for (size_t idx = 0; idx < orbsT2.size(); idx++) {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(42, {{18, 1}, {orbsT2[idx].hb, 1}}, orbsT2[idx].hor, orbsT2[idx].folds, E, br);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChart(42, E, 22, 0, 0, {{18, 4}, {orbsT2[idx].hb, 4}}, 0, nc);
      sNodes += nc; totalNodes += nc;
      string initExpr = "(init 42 (TreeChart.E [(18, 1), (" + to_string(orbsT2[idx].hb) + ", 1)] " +
                        pairListLit(orbsT2[idx].hor) + " " + pairListLit(orbsT2[idx].folds) + ") cl 0 0)";
      emitConcreteTwoHub(out, "ref_" + to_string(idx), 42, 18, 4, orbsT2[idx].hb, 4, initExpr, rt);
    }
    out += "def orbitsT2 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [\n";
    for (size_t k = 0; k < orbsT2.size(); k++) {
      out += "  (" + to_string(orbsT2[k].hb) + ", " + pairListLit(orbsT2[k].hor) + ", " + pairListLit(orbsT2[k].folds) + ")";
      out += (k + 1 < orbsT2.size()) ? ",\n" : "]\n\n";
    }
    out += "theorem refuted (hb : ℕ) (hor folds : List (ℕ × ℕ)) (hmem : (hb, hor, folds) ∈ orbitsT2) :\n"
           "    Refuted 42 [(18, 4), (hb, 4)] (init 42 (TreeChart.E [(18, 1), (hb, 1)] hor folds) cl 0 0) := by\n"
           "  simp only [orbitsT2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem\n"
           "  rcases hmem with";
    for (size_t k = 0; k < orbsT2.size(); k++) out += (k ? " |\n    ⟨rfl, rfl, rfl⟩" : " ⟨rfl, rfl, rfl⟩");
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbsT2.size(); k++) {
      out += "    ref_" + to_string(k) + (k + 1 < orbsT2.size() ? ",\n" : "]\n\n");
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT2\n";
    writeFile(outdir + "/CertsT2.lean", out);
    fprintf(stderr, "U-T42 t2: %zu orbits, %lld nodes\n", orbsT2.size(), sNodes);
  }

  // --- 5. Normalize.lean (precomputed exact lookup tables, O(N) verified by `decide +kernel`) ---
  {
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT0\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT1\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsT2\n\n"
                 "/-!\n# Precomputed orbit normalization tables for `TwoDegreeFour42`\n\n"
                 "Generated by `certgen.cpp U-T42`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.Normalize\n\n"
                 "open RootedTree TreeChart CertsT0 CertsT1 CertsT2\n\n"
                 "def validFolds : List (ℕ × ℕ) := " + pairListLit(validFolds) + "\n\n"
                 "def normEdge (σ : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=\n"
                 "  let a := σ e.1; let b := σ e.2\n"
                 "  if a ≤ b then (a, b) else (b, a)\n\n"
                 "def mapsEdgeSet (σ : ℕ → ℕ) (src dst : List (ℕ × ℕ)) : Bool :=\n"
                 "  (src.all fun e => dst.contains (normEdge σ e)) &&\n"
                 "  (dst.all fun d => src.any fun e => normEdge σ e == d)\n\n"
                 "def isFeas (near hor folds : List (ℕ × ℕ)) : Bool :=\n"
                 "  parents.all fun l => pairDeg hor l + pairDeg folds l ≤ 2 + excessOf near l\n\n";

    // Table 1: 1h2f
    out += "def lookup1h2f (a b : ℕ) : ℕ × (ℕ × ℕ) :=\n  match a, b with\n";
    for (auto& [e, cr] : tbl1h2f) {
      auto rep = orbs1h2f[cr.second];
      out += "  | " + to_string(e.first) + ", " + to_string(e.second) + " => (" + to_string(cr.first) +
             ", (" + to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    out += "  | _, _ => (0, (10, 11))\n\n";
    out += "theorem lookup1h2f_ok : ∀ a ∈ parents, ∀ b ∈ parents, a < b →\n"
           "    let r := lookup1h2f a b\n"
           "    r.2 ∈ orbits1h2f ∧ mapsEdgeSet (fullAut r.1) [(10, 12), (14, 16)] [(10, 12), (14, 16)] = true ∧\n"
           "    normEdge (fullAut r.1) r.2 = (a, b) := by decide +kernel\n\n";

    // Table 2: 2h0f (canonical first edge in {(10,11), (10,12), (10,14)})
    out += "def lookup2h0f (a₁ b₁ a₂ b₂ : ℕ) : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) :=\n  match a₁, b₁, a₂, b₂ with\n";
    for (auto& [key, cr] : tbl2h0f) {
      auto [a1, b1, a2, b2] = key;
      auto rep = orbs2h0f[cr.second];
      out += "  | " + to_string(a1) + ", " + to_string(b1) + ", " + to_string(a2) + ", " + to_string(b2) +
             " => (" + to_string(cr.first) + ", ((" + to_string(rep.first.first) + ", " + to_string(rep.first.second) +
             "), (" + to_string(rep.second.first) + ", " + to_string(rep.second.second) + ")))\n";
    }
    out += "  | _, _, _, _ => (0, ((10, 11), (10, 12)))\n\n";
    out += "theorem lookup2h0f_ok : ∀ e₁ ∈ [(10, 11), (10, 12), (10, 14)],\n"
           "    ∀ a ∈ parents, ∀ b ∈ parents, a < b → (a, b) ≠ e₁ →\n"
           "    let r := lookup2h0f e₁.1 e₁.2 a b\n"
           "    r.2 ∈ orbits2h0f ∧ mapsEdgeSet (fullAut r.1) [r.2.1, r.2.2] [e₁, (a, b)] = true := by decide +kernel\n\n";

    // Table 3: T1 (2h, 1f)
    out += "def lookupT1_2h1f (a b u v : ℕ) : ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)) :=\n  match a, b, u, v with\n";
    for (auto& [key, cr] : tblT1_2h1f) {
      auto [e, f] = key;
      auto& orb = orbsT1[cr.second];
      out += "  | " + to_string(e.first) + ", " + to_string(e.second) + ", " + to_string(f.first) + ", " + to_string(f.second) +
             " => (" + to_string(cr.first) + ", (" + pairListLit(orb.hor) + ", " + pairListLit(orb.folds) + "))\n";
    }
    out += "  | _, _, _, _ => (0, ([], []))\n\n";
    out += "theorem lookupT1_2h1f_ok : ∀ a ∈ parents, ∀ b ∈ parents, a < b → (a, b) ≠ (14, 18) →\n"
           "    ∀ f ∈ validFolds, isFeas [(18, 1)] [(14, 18), (a, b)] [f] = true →\n"
           "    let r := lookupT1_2h1f a b f.1 f.2\n"
           "    r.1 < 512 ∧ fullAut r.1 18 = 18 ∧ r.2 ∈ orbitsT1 ∧\n"
           "    mapsEdgeSet (fullAut r.1) r.2.1 [(14, 18), (a, b)] = true ∧\n"
           "    mapsEdgeSet (fullAut r.1) r.2.2 [f] = true := by decide +kernel\n\n";

    // Table 4: T1 (1h, 3f)
    out += "def lookupT1_1h3f (i j k : ℕ) : ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)) :=\n  match i, j, k with\n";
    for (auto& [key, cr] : tblT1_1h3f) {
      auto [i, j, k] = key;
      auto& orb = orbsT1[cr.second];
      out += "  | " + to_string(i) + ", " + to_string(j) + ", " + to_string(k) +
             " => (" + to_string(cr.first) + ", (" + pairListLit(orb.hor) + ", " + pairListLit(orb.folds) + "))\n";
    }
    out += "  | _, _, _ => (0, ([], []))\n\n";
    out += "theorem lookupT1_1h3f_ok : ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, ∀ k ∈ List.range 12,\n"
           "    i < j → j < k →\n"
           "    let fs := [validFolds.getD i (10, 12), validFolds.getD j (10, 12), validFolds.getD k (10, 12)]\n"
           "    isFeas [(18, 1)] [(14, 18)] fs = true →\n"
           "    let r := lookupT1_1h3f i j k\n"
           "    r.1 < 512 ∧ fullAut r.1 18 = 18 ∧ r.2 ∈ orbitsT1 ∧\n"
           "    mapsEdgeSet (fullAut r.1) r.2.1 [(14, 18)] = true ∧\n"
           "    mapsEdgeSet (fullAut r.1) r.2.2 fs = true := by decide +kernel\n\n";

    // Table 5: T2 (3h, 0f)
    out += "def lookupT2_3h0f (hb a b : ℕ) : ℕ × (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=\n  match hb, a, b with\n";
    for (auto& [key, cr] : tblT2_3h0f) {
      auto [hb, e] = key;
      auto& orb = orbsT2[cr.second];
      out += "  | " + to_string(hb) + ", " + to_string(e.first) + ", " + to_string(e.second) +
             " => (" + to_string(cr.first) + ", (" + to_string(orb.hb) + ", " + pairListLit(orb.hor) + ", " + pairListLit(orb.folds) + "))\n";
    }
    out += "  | _, _, _ => (0, (19, [], []))\n\n";
    out += "theorem lookupT2_3h0f_ok : ∀ hb ∈ [19, 20], ∀ a ∈ parents, ∀ b ∈ parents, a < b →\n"
           "    (a, b) ≠ (10, 18) → (a, b) ≠ (14, hb) → (a, b) ≠ (18, hb) →\n"
           "    isFeas [(18, 1), (hb, 1)] [(10, 18), (14, hb), (a, b)] [] = true →\n"
           "    let r := lookupT2_3h0f hb a b\n"
           "    r.1 < 1024 ∧ r.2.1 = hb ∧\n"
           "    ((fullAut r.1 18 = 18 ∧ fullAut r.1 hb = hb) ∨ (fullAut r.1 18 = hb ∧ fullAut r.1 hb = 18)) ∧\n"
           "    r.2 ∈ orbitsT2 ∧\n"
           "    mapsEdgeSet (fullAut r.1) r.2.2.1 [(10, 18), (14, hb), (a, b)] = true ∧\n"
           "    r.2.2.2 = [] := by decide +kernel\n\n";

    // Table 6: T2 (2h, 2f)
    out += "def lookupT2_2h2f (hb i j : ℕ) : ℕ × (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=\n  match hb, i, j with\n";
    for (auto& [key, cr] : tblT2_2h2f) {
      auto [hb, i, j] = key;
      auto& orb = orbsT2[cr.second];
      out += "  | " + to_string(hb) + ", " + to_string(i) + ", " + to_string(j) +
             " => (" + to_string(cr.first) + ", (" + to_string(orb.hb) + ", " + pairListLit(orb.hor) + ", " + pairListLit(orb.folds) + "))\n";
    }
    out += "  | _, _, _ => (0, (19, [], []))\n\n";
    out += "theorem lookupT2_2h2f_ok : ∀ hb ∈ [19, 20], ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, i < j →\n"
           "    let fs := [validFolds.getD i (10, 12), validFolds.getD j (10, 12)]\n"
           "    isFeas [(18, 1), (hb, 1)] [(10, 18), (14, hb)] fs = true →\n"
           "    let r := lookupT2_2h2f hb i j\n"
           "    r.1 < 1024 ∧ r.2.1 = hb ∧\n"
           "    ((fullAut r.1 18 = 18 ∧ fullAut r.1 hb = hb) ∨ (fullAut r.1 18 = hb ∧ fullAut r.1 hb = 18)) ∧\n"
           "    r.2 ∈ orbitsT2 ∧\n"
           "    mapsEdgeSet (fullAut r.1) r.2.2.1 [(10, 18), (14, hb)] = true ∧\n"
           "    mapsEdgeSet (fullAut r.1) r.2.2.2 fs = true := by decide +kernel\n\n";

    out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.Normalize\n";
    writeFile(outdir + "/Normalize.lean", out);
  }
  fprintf(stderr, "U-T42 GRAND TOTAL: %lld nodes\n", totalNodes);
}

// ---------------------------------------------------------------------------
// Universal generator for MixedHub43 (`U-M43`)
// ---------------------------------------------------------------------------

static int mcAut(int code, int i) {
  if (code & 1) {
    switch (i) {
      case 1: i = 2; break; case 2: i = 1; break;
      case 4: i = 6; break; case 6: i = 4; break;
      case 5: i = 7; break; case 7: i = 5; break;
      case 11: i = 14; break; case 14: i = 11; break;
      case 12: i = 15; break; case 15: i = 12; break;
      case 13: i = 16; break; case 16: i = 13; break;
      default: break;
    }
  }
  if (code & 2) { if (i == 12) i = 13; else if (i == 13) i = 12; }
  if (code & 4) { if (i == 15) i = 16; else if (i == 16) i = 15; }
  if (code & 8) {
    switch (i) {
      case 8: i = 9; break; case 9: i = 8; break;
      case 17: i = 19; break; case 19: i = 17; break;
      case 18: i = 20; break; case 20: i = 18; break;
      default: break;
    }
  }
  if (code & 16) { if (i == 17) i = 18; else if (i == 18) i = 17; }
  if (code & 32) { if (i == 19) i = 20; else if (i == 20) i = 19; }
  return i;
}

static int solveUniversalChartBest(int nVerts, const vector<pair<int, int>>& E, int nClosed,
                                   const vector<pair<int, int>>& baseEx, U ignoreMask,
                                   int maxVar, int& totalNodesOut) {
  N = nVerts; FULL = (N == 64) ? ~0ULL : bit(N) - 1;
  State S0{};
  for (auto [a, b] : E) addE(S0, a, b);
  for (int i = 0; i < nClosed; i++) S0.S |= bit(i);
  addA(S0, 0, 0);
  uOpenV.clear(); for (int i = nClosed; i < N; i++) uOpenV.push_back(i);
  for (int i = 0; i < N; i++) delta[i] = 3;
  for (auto [u, dg] : baseEx) delta[u] = dg;

  pool.clear(); pieces.clear(); holeStates.clear();
  vector<int> bc;
  int rt = -1;
  if (baseCycleU(S0, bc)) {
    rt = mkl(bc.size() == 4 ? CYC4 : CYC8, 0, bc);
  } else {
    int d[64][64];
    for (int s = 0; s < N; s++) {
      fill(d[s], d[s] + N, 99); d[s][s] = 0;
      queue<int> q; q.push(s);
      while (!q.empty()) {
        int x = q.front(); q.pop();
        for (U z = S0.P[x]; z;) { int y = take(z); if (d[s][y] == 99) { d[s][y] = d[s][x] + 1; q.push(y); } }
      }
    }
    vector<pair<pair<int, int>, vector<int>>> unsafe;
    for (size_t a = 0; a < uOpenV.size(); a++)
      for (size_t b = a + 1; b < uOpenV.size(); b++) {
        vector<int> cyc;
        if (cycleWith(S0, uOpenV[a], uOpenV[b], cyc)) unsafe.push_back({{uOpenV[a], uOpenV[b]}, cyc});
      }
    State S1 = S0;
    for (auto& e : unsafe) addA(S1, e.first.first, e.first.second);
    vector<Clause> baseClauses;
    for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (d[a][b] > 4) {
      int da = 99, db = 99;
      for (int r : uOpenV) { da = min(da, d[a][r]); db = min(db, d[b][r]); }
      if (da + db < 3) continue;
      Clause cl{a, b, {}};
      for (size_t x = 0; x < uOpenV.size(); x++) for (size_t y = x + 1; y < uOpenV.size(); y++) {
        int i = uOpenV[x], j = uOpenV[y];
        if (!(S1.A[i] & bit(j)) && (d[a][i] + d[b][j] <= 3 || d[a][j] + d[b][i] <= 3)) cl.pr.push_back({i, j});
      }
      baseClauses.push_back(cl);
    }
    vector<int> baseOpen = uOpenV;
    vector<Node> bestPool;
    int bestRt = -1, bestNc = 1e9;
    uint64_t rng = 0x123456789abcdefULL;
    for (int v = 0; v < maxVar; v++) {
      uOpenV = baseOpen;
      clauses = baseClauses;
      if (v > 0) {
        for (size_t i = uOpenV.size(); i > 1; i--) {
          rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
          swap(uOpenV[i - 1], uOpenV[(rng >> 33) % i]);
        }
        for (size_t i = clauses.size(); i > 1; i--) {
          rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
          swap(clauses[i - 1], clauses[(rng >> 33) % i]);
        }
      }
      pool.clear(); openLeaf = false;
      int r = solveFastU(S1, ignoreMask);
      if (openLeaf) { fprintf(stderr, "OPEN leaf in U-M43 solver!\n"); exit(1); }
      for (int k = (int)unsafe.size() - 1; k >= 0; k--) {
        int y = mkl(unsafe[k].second.size() == 4 ? CYC4 : CYC8, 0, unsafe[k].second);
        r = mk(SPLIT, unsafe[k].first.first, unsafe[k].first.second, y, r);
      }
      int nc = nodeCount(r);
      if (nc < bestNc) { bestNc = nc; bestRt = r; bestPool = pool; }
      if (bestNc <= 2000) break;
    }
    pool = move(bestPool);
    rt = bestRt;
  }
  totalNodesOut = nodeCount(rt);
  if (!replay(rt, S0)) { fprintf(stderr, "U-M43 replay failed\n"); exit(1); }
  for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(rt, i)) {
    fprintf(stderr, "U-M43 cert mentions ignored vertex %d\n", i); exit(1);
  }
  cut(rt, S0);
  for (auto& p : pieces) holeStates.push_back(p.second);
  for (size_t k = 0; k < pieces.size(); k++) {
    if (!replay(pieces[k].first, pieces[k].second)) { fprintf(stderr, "U-M43 piece %zu replay failed\n", k); exit(1); }
    for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(pieces[k].first, i)) {
      fprintf(stderr, "U-M43 piece %zu mentions ignored vertex %d\n", k, i); exit(1);
    }
  }
  if (!replay(rt, S0)) { fprintf(stderr, "U-M43 post-cut root replay failed\n"); exit(1); }
  return rt;
}

// Emit universal refutation adding a second unmentioned hub `q ∈ hubSetExpr` of degree `D2`
// to a fixed first hub `(p0, D1)` via `Completion.check_add_second`.
static void emitAddSecond(string& out, const string& tag, int nVerts,
                          int p0, int D1, int D2, const string& initExpr,
                          const string& hubSetExpr, int rt) {
  int np = (int)pieces.size();
  string ex1 = "[(" + to_string(p0) + ", " + to_string(D1) + ")]";
  string ex2 = "[(" + to_string(p0) + ", " + to_string(D1) + "), (q, " + to_string(D2) + ")]";
  auto rList = [&](int k) {
    string t = "[";
    for (int j = 0; j < k; j++) { if (j) t += ", "; t += stateLit(pieces[j].second); }
    return t + "]";
  };
  for (int k = 0; k < np; k++) {
    string pcStr; emitTerm(pcStr, pieces[k].first);
    string st = stateLit(pieces[k].second);
    string cName = tag + "_c" + to_string(k);
    out += "noncomputable def " + cName + " : Cert :=\n  " + pcStr + "\n\n";
    out += "theorem " + tag + "_chk" + to_string(k) + " : check " + to_string(nVerts) + " " + rList(k) +
           " " + ex1 + " " + cName + " " + st + ".1 " + st + ".2.1 " + st + ".2.2 = true := by decide +kernel\n";
    out += "theorem " + tag + "_nm" + to_string(k) + " : ((" + hubSetExpr + ").all fun u => !mentions " +
           cName + " u) = true := by decide +kernel\n\n";
  }
  string rtStr; emitTerm(rtStr, rt);
  out += "noncomputable def " + tag + "_c : Cert :=\n  " + rtStr + "\n\n";
  out += "theorem " + tag + "_chk : check " + to_string(nVerts) + " " + rList(np) + " " + ex1 + " " + tag +
         "_c " + initExpr + ".1 " + initExpr + ".2.1 " + initExpr + ".2.2 = true := by decide +kernel\n";
  out += "theorem " + tag + "_nm : ((" + hubSetExpr + ").all fun u => !mentions " + tag +
         "_c u) = true := by decide +kernel\n\n";
  out += "theorem " + tag + " (q : ℕ) (hq : q ∈ " + hubSetExpr + ") :\n"
         "    Refuted " + to_string(nVerts) + " " + ex2 + " " + initExpr + " := by\n";
  for (int k = 0; k < np; k++) {
    string hr = "refuted_nil";
    for (int j = k - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
    string hm = "(by simpa using List.all_eq_true.mp " + tag + "_nm" + to_string(k) + " q hq)";
    out += "  have hp" + to_string(k) + " : Refuted " + to_string(nVerts) + " " + ex2 + " " + stateLit(pieces[k].second) + " :=\n";
    out += "    check_sound (R := " + rList(k) + ") " + hr + " " + tag + "_c" + to_string(k) +
           " _ _ _ (check_add_second _ _ _ " + hm + " " + tag + "_chk" + to_string(k) + ")\n";
  }
  string hr = "refuted_nil";
  for (int j = np - 1; j >= 0; j--) hr = "(refuted_cons hp" + to_string(j) + " " + hr + ")";
  string hm = "(by simpa using List.all_eq_true.mp " + tag + "_nm q hq)";
  out += "  exact check_sound (R := " + rList(np) + ") " + hr + " " + tag + "_c _ _ _ (check_add_second _ _ _ " +
         hm + " " + tag + "_chk)\n\n";
}

static void emitTwoLevelMatch(string& out, const string& keyExpr,
                              const map<int, string>& tbl, const string& defVal,
                              int bucket = 64) {
  map<int, vector<pair<int, string>>> byHi;
  for (auto& [k, v] : tbl) byHi[k / bucket].push_back({k % bucket, v});
  if ((int)tbl.size() <= 80) {
    out += "  match " + keyExpr + " with\n";
    for (auto& [k, v] : tbl) out += "  | " + to_string(k) + " => " + v + "\n";
    out += "  | _ => " + defVal + "\n\n";
    return;
  }
  out += "  let k := " + keyExpr + "\n  match k / " + to_string(bucket) + " with\n";
  for (auto& [hi, vec] : byHi) {
    out += "  | " + to_string(hi) + " =>\n    match k % " + to_string(bucket) + " with\n";
    for (auto& [lo, v] : vec) out += "    | " + to_string(lo) + " => " + v + "\n";
    out += "    | _ => " + defVal + "\n";
  }
  out += "  | _ => " + defVal + "\n\n";
}

static void runUM43(const string& outdir) {
  long long totalNodes = 0;
  vector<pair<int, int>> allHor, validFolds, foldsBC, allHorT3, mAllHor, validMFolds;
  for (int i = 10; i < 22; i++) for (int j = i + 1; j < 22; j++) {
    allHor.push_back({i, j});
    if ((i - 10) / 4 == (j - 10) / 4 && (i - 10) / 2 != (j - 10) / 2) {
      validFolds.push_back({i, j});
      if (i >= 14) foldsBC.push_back({i, j});
    }
    if (make_pair(i, j) != make_pair(10, 14) && !(i < 12 && 12 <= j && j < 14))
      allHorT3.push_back({i, j});
  }
  int mPar[11] = {4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
  int mBr[11]  = {-1, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2};
  for (int i = 0; i < 11; i++) for (int j = i + 1; j < 11; j++) {
    mAllHor.push_back({10 + i, 10 + j});
    if (mBr[i] >= 0 && mBr[i] == mBr[j] && mPar[i] != mPar[j])
      validMFolds.push_back({10 + i, 10 + j});
  }
  auto mapEdge = [](int code, pair<int, int> e) -> pair<int, int> {
    return minmax(tcFullAut(code, e.first), tcFullAut(code, e.second));
  };
  auto mapList = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mapEdge(code, e));
    sort(r.begin(), r.end());
    return r;
  };
  auto mMapEdge = [](int code, pair<int, int> e) -> pair<int, int> {
    return minmax(mcAut(code, e.first), mcAut(code, e.second));
  };
  auto mMapList = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mMapEdge(code, e));
    sort(r.begin(), r.end());
    return r;
  };
  auto mLabelMask = [](int u) -> int {
    if (u == 10) return 3;
    if (u < 14) return 1;
    if (u < 17) return 2;
    return 4;
  };
  auto mBranchCov = [&](int h4, int h5, const vector<pair<int, int>>& hor) -> int {
    int m = mLabelMask(h4) | mLabelMask(h5);
    for (auto [a, b] : hor) {
      if (a == h4 || a == h5) m |= mLabelMask(b);
      if (b == h4 || b == h5) m |= mLabelMask(a);
    }
    return m;
  };

  // ==================== 1. CertsT0.lean & NormalizeT0.lean ====================
  {
    vector<vector<pair<int, int>>> orbs0h3f;
    map<tuple<int, int, int>, pair<int, int>> tbl0h3f;
    for (int i = 0; i < 12; i++) for (int j = i + 1; j < 12; j++) for (int k = j + 1; k < 12; k++) {
      vector<pair<int, int>> fs = {validFolds[i], validFolds[j], validFolds[k]};
      int b1 = (fs[0].first - 10) / 4, b2 = (fs[1].first - 10) / 4, b3 = (fs[2].first - 10) / 4;
      if (b1 != b2 && b1 != b3 && b2 != b3) continue; // killed analytically (3 fold-branches > 2 hubs)
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(43, {}, {}, fs, E, br)) continue;
      if (tbl0h3f.count({i, j, k})) continue;
      int repIdx = (int)orbs0h3f.size();
      orbs0h3f.push_back(fs);
      for (int c = 0; c < 3072; c++) {
        auto img = mapList(c, fs);
        int idx[3]; bool ok = true;
        for (int t = 0; t < 3; t++) {
          auto it = find(validFolds.begin(), validFolds.end(), img[t]);
          if (it == validFolds.end()) { ok = false; break; }
          idx[t] = (int)(it - validFolds.begin());
        }
        if (ok && idx[0] < idx[1] && idx[1] < idx[2]) {
          auto key = make_tuple(idx[0], idx[1], idx[2]);
          if (!tbl0h3f.count(key)) tbl0h3f[key] = {c, repIdx};
        }
      }
    }

    // 1h1f with fold fixed to (18, 20)
    vector<int> stab1820;
    for (int c = 0; c < 3072; c++) if (mapEdge(c, {18, 20}) == make_pair(18, 20)) stab1820.push_back(c);
    vector<pair<int, int>> orbs1h1fAll;
    map<pair<int, int>, pair<int, int>> tbl1h1f; // repIdx == -1 means special (10, 14)
    // Reserve (10, 14) first as special orbit (-1)
    for (int c : stab1820) {
      auto img = mapEdge(c, {10, 14});
      if (!tbl1h1f.count(img)) tbl1h1f[img] = {c, -1};
    }
    for (auto e : allHor) {
      if (tbl1h1f.count(e)) continue;
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(43, {}, {e}, {{18, 20}}, E, br)) continue;
      int repIdx = (int)orbs1h1fAll.size();
      orbs1h1fAll.push_back(e);
      for (int c : stab1820) {
        auto img = mapEdge(c, e);
        if (!tbl1h1f.count(img)) tbl1h1f[img] = {c, repIdx};
      }
    }

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked hub-independent certificates for `MixedHub43` (`t = 0`)\n\n"
                 "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT0\n\n"
                 "open Completion TreeChart\n\n";
    U ignAll = 0; for (int v = 22; v < 43; v++) ignAll |= bit(v);
    long long sNodes = 0;
    for (size_t k = 0; k < orbs0h3f.size(); k++) {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(43, {}, {}, orbs0h3f[k], E, br);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 22, {}, ignAll, 8, nc);
      sNodes += nc; totalNodes += nc;
      string tag = "ref_0h3f_" + to_string(k);
      string initExpr = "(init 43 (TreeChart.E [] [] " + pairListLit(orbs0h3f[k]) + ") cl 0 0)";
      emitTwoHubUniversal(out, tag, 43, 4, 5, initExpr, "(allRim 43)", 0, 0, rt);
    }
    out += "def orbits0h3f : List (List (ℕ × ℕ)) := [\n";
    for (size_t k = 0; k < orbs0h3f.size(); k++)
      out += "  " + pairListLit(orbs0h3f[k]) + (k + 1 < orbs0h3f.size() ? ",\n" : "]\n\n");
    out += "theorem refuted_0h3f (fs : List (ℕ × ℕ)) (hfs : fs ∈ orbits0h3f) (p q : ℕ)\n"
           "    (hp : p ∈ allRim 43) (hq : q ∈ allRim 43) :\n"
           "    Refuted 43 [(p, 4), (q, 5)] (init 43 (TreeChart.E [] [] fs) cl 0 0) := by\n"
           "  simp only [orbits0h3f, List.mem_cons, List.not_mem_nil, or_false] at hfs\n"
           "  rcases hfs with";
    for (size_t k = 0; k < orbs0h3f.size(); k++) out += (k ? " | rfl" : " rfl");
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbs0h3f.size(); k++)
      out += "    ref_0h3f_" + to_string(k) + " p q hp hq" + (k + 1 < orbs0h3f.size() ? ",\n" : "]\n\n");

    for (size_t k = 0; k < orbs1h1fAll.size(); k++) {
      auto [a, b] = orbs1h1fAll[k];
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(43, {}, {{a, b}}, {{18, 20}}, E, br);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 22, {}, ignAll, 8, nc);
      sNodes += nc; totalNodes += nc;
      string tag = "ref_1h1f_" + to_string(a) + "_" + to_string(b);
      string initExpr = "(init 43 (TreeChart.E [] [(" + to_string(a) + ", " + to_string(b) + ")] [(18, 20)]) cl 0 0)";
      emitTwoHubUniversal(out, tag, 43, 4, 5, initExpr, "(allRim 43)", 0, 0, rt);
    }
    out += "def orbits1h1fAll : List (ℕ × ℕ) := " + pairListLit(orbs1h1fAll) + "\n\n";
    out += "theorem refuted_1h1f_all (e : ℕ × ℕ) (he : e ∈ orbits1h1fAll) (p q : ℕ)\n"
           "    (hp : p ∈ allRim 43) (hq : q ∈ allRim 43) :\n"
           "    Refuted 43 [(p, 4), (q, 5)] (init 43 (TreeChart.E [] [e] [(18, 20)]) cl 0 0) := by\n"
           "  simp only [orbits1h1fAll, List.mem_cons, List.not_mem_nil, or_false] at he\n"
           "  rcases he with";
    for (size_t k = 0; k < orbs1h1fAll.size(); k++) out += (k ? " | rfl" : " rfl");
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbs1h1fAll.size(); k++) {
      auto [a, b] = orbs1h1fAll[k];
      out += "    ref_1h1f_" + to_string(a) + "_" + to_string(b) + " p q hp hq" +
             (k + 1 < orbs1h1fAll.size() ? ",\n" : "]\n\n");
    }

    // Special orbit e=(10, 14), f=(18, 20): hubs in branch 2 ∪ branch 3!
    {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(43, {}, {{10, 14}}, {{18, 20}}, E, br);
      assert(ok);
      U ignBC = 0; for (int v = 22; v < 43; v++) if (br[v] == 2 || br[v] == 3) ignBC |= bit(v);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 22, {}, ignBC, 8, nc);
      sNodes += nc; totalNodes += nc;
      out += "def rimBC_10_14 : List ℕ :=\n"
             "  branchRim 43 [] [(10, 14)] [(18, 20)] 2 ++ branchRim 43 [] [(10, 14)] [(18, 20)] 3\n\n";
      string initExpr = "(init 43 (TreeChart.E [] [(10, 14)] [(18, 20)]) cl 0 0)";
      emitTwoHubUniversal(out, "refuted_1h1f_10_14", 43, 4, 5, initExpr, "rimBC_10_14", 0, 0, rt);
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT0\n";
    writeFile(outdir + "/CertsT0.lean", out);
    fprintf(stderr, "U-M43 t0: %zu 0h3f + %zu+1 1h1f, %lld nodes\n", orbs0h3f.size(), orbs1h1fAll.size(), sNodes);

    // NormalizeT0.lean
    string nout = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT0\n\n"
                  "/-!\n# Precomputed orbit normalization tables for `MixedHub43` (`t = 0`)\n\n"
                  "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT0\n\n"
                  "open RootedTree TreeChart Defs CertsT0\n\n";
    nout += "def lookup0h3f (i j k : ℕ) : ℕ × List (ℕ × ℕ) :=\n  match i * 144 + j * 12 + k with\n";
    for (auto& [key, cr] : tbl0h3f) {
      auto [i, j, k] = key;
      nout += "  | " + to_string(i * 144 + j * 12 + k) + " => (" + to_string(cr.first) + ", " +
              pairListLit(orbs0h3f[cr.second]) + ")\n";
    }
    nout += "  | _ => (0, [])\n\n";
    nout += "theorem lookup0h3f_ok : ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, ∀ k ∈ List.range 12,\n"
            "    i < j → j < k →\n"
            "    let f₁ := validFolds.getD i (10, 12)\n"
            "    let f₂ := validFolds.getD j (10, 12)\n"
            "    let f₃ := validFolds.getD k (10, 12)\n"
            "    notAllThreeBranches f₁ f₂ f₃ = true → isFeas [] [] [f₁, f₂, f₃] = true →\n"
            "    let r := lookup0h3f i j k\n"
            "    r.2 ∈ orbits0h3f ∧ mapsEdgeSet (fullAut r.1) r.2 [f₁, f₂, f₃] = true := by decide +kernel\n\n";
    nout += "def lookup1h1f (a b : ℕ) : ℕ × (ℕ × ℕ) :=\n  match a * 32 + b with\n";
    for (auto& [e, cr] : tbl1h1f) {
      pair<int, int> rep = (cr.second < 0) ? make_pair(10, 14) : orbs1h1fAll[cr.second];
      nout += "  | " + to_string(e.first * 32 + e.second) + " => (" + to_string(cr.first) + ", (" +
              to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    nout += "  | _ => (0, (10, 14))\n\n";
    nout += "theorem lookup1h1f_ok : ∀ a ∈ parents, ∀ b ∈ parents, a < b →\n"
            "    isFeas [] [(a, b)] [(18, 20)] = true →\n"
            "    let r := lookup1h1f a b\n"
            "    (r.2 = (10, 14) ∨ r.2 ∈ orbits1h1fAll) ∧\n"
            "    normEdge (fullAut r.1) (18, 20) = (18, 20) ∧\n"
            "    normEdge (fullAut r.1) r.2 = (a, b) := by decide +kernel\n\n";
    nout += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT0\n";
    writeFile(outdir + "/NormalizeT0.lean", nout);
  }

  // ==================== 2. CertsB3.lean & NormalizeB3.lean ====================
  {
    struct B3Orb { int h4, h5; vector<pair<int, int>> hor, folds; };
    vector<B3Orb> orbsB3T3;
    map<tuple<int, int, int, int>, pair<int, int>> tblB3_1h;
    map<tuple<int, int, int, int>, pair<int, int>> tblB3_2f;

    // 1h0f
    for (int h4 = 10; h4 < 21; h4++) for (int h5 = 10; h5 < 21; h5++) if (h4 != h5) {
      for (auto e : mAllHor) {
        if (mBranchCov(h4, h5, {e}) != 7) continue;
        vector<pair<int, int>> E;
        if (!buildMergedChart(43, {{h4, 1}, {h5, 2}}, {e}, {}, E)) continue;
        auto key = make_tuple(h4, h5, e.first, e.second);
        if (tblB3_1h.count(key)) continue;
        int repIdx = (int)orbsB3T3.size();
        orbsB3T3.push_back({h4, h5, {e}, {}});
        for (int c = 0; c < 64; c++) {
          int ih4 = mcAut(c, h4), ih5 = mcAut(c, h5);
          auto ie = mMapEdge(c, e);
          auto ikey = make_tuple(ih4, ih5, ie.first, ie.second);
          if (!tblB3_1h.count(ikey)) tblB3_1h[ikey] = {c, repIdx};
        }
      }
    }
    // 0h2f
    for (int h4 = 10; h4 < 21; h4++) for (int h5 = 10; h5 < 21; h5++) if (h4 != h5) {
      if (mBranchCov(h4, h5, {}) != 7) continue;
      for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
        vector<pair<int, int>> fs = {validMFolds[i], validMFolds[j]};
        vector<pair<int, int>> E;
        if (!buildMergedChart(43, {{h4, 1}, {h5, 2}}, {}, fs, E)) continue;
        auto key = make_tuple(h4, h5, i, j);
        if (tblB3_2f.count(key)) continue;
        int repIdx = (int)orbsB3T3.size();
        orbsB3T3.push_back({h4, h5, {}, fs});
        for (int c = 0; c < 64; c++) {
          int ih4 = mcAut(c, h4), ih5 = mcAut(c, h5);
          auto ifs = mMapList(c, fs);
          int ii = (int)(find(validMFolds.begin(), validMFolds.end(), ifs[0]) - validMFolds.begin());
          int jj = (int)(find(validMFolds.begin(), validMFolds.end(), ifs[1]) - validMFolds.begin());
          if (ii < jj && jj < 8) {
            auto ikey = make_tuple(ih4, ih5, ii, jj);
            if (!tblB3_2f.count(ikey)) tblB3_2f[ikey] = {c, repIdx};
          }
        }
      }
    }

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for `MixedHub43` (`b₃ = 1`, `t ∈ {2, 3}`)\n\n"
                 "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsB3\n\n"
                 "open Completion MergedChart Defs\n\n";
    long long sNodes = 0;

    // b3=1, t=2: h5=10, h4 in mBranchCRim, 2 fold orbits
    for (auto f : vector<pair<int, int>>{{11, 12}, {17, 19}}) {
      vector<pair<int, int>> E;
      bool ok = buildMergedChart(43, {{10, 2}}, {}, {f}, E);
      assert(ok);
      U ign = 0;
      for (auto [u, v] : E) if (u >= 17 && u <= 20 && v >= 21) ign |= bit(v);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 21, {{10, 5}}, ign, 16, nc);
      sNodes += nc; totalNodes += nc;
      string tag = "ref_b3_t2_h10_" + to_string(f.first) + "_" + to_string(f.second);
      string fLit = pairListLit({f});
      string initExpr = "(init 43 (MergedChart.E [(10, 2)] [] " + fLit + ") mcl 0 0)";
      string hubSet = "(mBranchCRim 43 [(10, 2)] [] " + fLit + ")";
      emitAddSecond(out, tag, 43, 10, 5, 4, initExpr, hubSet, rt);
    }
    // b3=1, t=2: h5=17, h4=22 (unique rim child of 10), 3 fold orbits
    for (auto f : vector<pair<int, int>>{{11, 12}, {17, 19}, {18, 19}}) {
      vector<pair<int, int>> E;
      bool ok = buildMergedChart(43, {{17, 2}}, {}, {f}, E);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 21, {{22, 4}, {17, 5}}, 0, 16, nc);
      sNodes += nc; totalNodes += nc;
      string tag = "ref_b3_t2_h17_" + to_string(f.first) + "_" + to_string(f.second);
      string initExpr = "(init 43 (MergedChart.E [(17, 2)] [] " + pairListLit({f}) + ") mcl 0 0)";
      emitConcreteTwoHub(out, tag, 43, 22, 4, 17, 5, initExpr, rt);
    }

    // b3=1, t=3: chunked List.all for uncut certs, emitConcreteTwoHub for any cut cert
    struct ChunkItem { B3Orb orb; string certStr; int nc; };
    vector<ChunkItem> uncut;
    vector<pair<B3Orb, string>> cutItems;
    for (size_t k = 0; k < orbsB3T3.size(); k++) {
      auto& o = orbsB3T3[k];
      vector<pair<int, int>> E;
      bool ok = buildMergedChart(43, {{o.h4, 1}, {o.h5, 2}}, o.hor, o.folds, E);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 21, {{o.h4, 4}, {o.h5, 5}}, 0, 64, nc);
      sNodes += nc; totalNodes += nc;
      if (!pieces.empty()) {
        string tag = "ref_b3_t3_cut_" + to_string(cutItems.size());
        string initExpr = "(init 43 (MergedChart.E [(" + to_string(o.h4) + ", 1), (" +
                          to_string(o.h5) + ", 2)] " + pairListLit(o.hor) + " " + pairListLit(o.folds) + ") mcl 0 0)";
        emitConcreteTwoHub(out, tag, 43, o.h4, 4, o.h5, 5, initExpr, rt);
        cutItems.push_back({o, tag});
      } else {
        string cs; emitTerm(cs, rt);
        uncut.push_back({o, cs, nc});
      }
    }

    out += "abbrev B3Spec := ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)\n\n";
    out += "noncomputable def checkB3Entry (entry : B3Spec × Cert) : Bool :=\n"
           "  let (h4, h5, hor, folds) := entry.1\n"
           "  let st := init 43 (MergedChart.E [(h4, 1), (h5, 2)] hor folds) mcl 0 0\n"
           "  check 43 [] [(h4, 4), (h5, 5)] entry.2 st.1 st.2.1 st.2.2\n\n";

    auto b3SpecLit = [](const B3Orb& o) {
      return "(" + to_string(o.h4) + ", " + to_string(o.h5) + ", " +
             pairListLit(o.hor) + ", " + pairListLit(o.folds) + ")";
    };

    int nChunks = 0;
    size_t pos = 0;
    while (pos < uncut.size()) {
      int acc = 0;
      size_t start = pos;
      while (pos < uncut.size() && (pos == start || (acc + uncut[pos].nc <= 3500 && pos - start < 40))) {
        acc += uncut[pos].nc;
        pos++;
      }
      string cn = "b3Chunk" + to_string(nChunks);
      out += "noncomputable def " + cn + " : List (B3Spec × Cert) := [\n";
      for (size_t i = start; i < pos; i++) {
        out += "  (" + b3SpecLit(uncut[i].orb) + ",\n   " + uncut[i].certStr + ")" +
               (i + 1 < pos ? ",\n" : "]\n\n");
      }
      out += "def " + cn + "Orbits : List B3Spec := [\n";
      for (size_t i = start; i < pos; i++) {
        out += "  " + b3SpecLit(uncut[i].orb) + (i + 1 < pos ? ",\n" : "]\n\n");
      }
      out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
      out += "theorem " + cn + "_ok : " + cn + ".all checkB3Entry = true := by decide +kernel\n\n";
      nChunks++;
    }
    out += "def orbitsB3T3 : List B3Spec :=\n  [";
    for (size_t k = 0; k < cutItems.size(); k++)
      out += (k ? ", " : "") + b3SpecLit(cutItems[k].first);
    out += "]";
    for (int k = 0; k < nChunks; k++) out += " ++ b3Chunk" + to_string(k) + "Orbits";
    out += "\n\n";

    out += "private theorem refuted_of_chunk {xs : List (B3Spec × Cert)}\n"
           "    (hok : xs.all checkB3Entry = true) {s : B3Spec} (hs : s ∈ xs.map Prod.fst) :\n"
           "    Refuted 43 [(s.1, 4), (s.2.1, 5)]\n"
           "      (init 43 (MergedChart.E [(s.1, 1), (s.2.1, 2)] s.2.2.1 s.2.2.2) mcl 0 0) := by\n"
           "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
           "  have he := List.all_eq_true.mp hok _ hmem\n"
           "  dsimp only [checkB3Entry, init] at he\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n";

    out += "theorem refuted_b3_t3 (s : B3Spec) (hs : s ∈ orbitsB3T3) :\n"
           "    Refuted 43 [(s.1, 4), (s.2.1, 5)]\n"
           "      (init 43 (MergedChart.E [(s.1, 1), (s.2.1, 2)] s.2.2.1 s.2.2.2) mcl 0 0) := by\n"
           "  simp only [orbitsB3T3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs\n";
    string pat;
    if (!cutItems.empty()) {
      pat = "rfl";
      for (size_t k = 1; k < cutItems.size(); k++) pat = "(" + pat + " | rfl)";
      for (int k = 0; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    } else {
      pat = "h0";
      for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    }
    out += "  rcases hs with " + pat + "\n";
    for (size_t k = 0; k < cutItems.size(); k++)
      out += "  · exact " + cutItems[k].second + "\n";
    for (int k = 0; k < nChunks; k++)
      out += "  · rw [b3Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
             "; exact refuted_of_chunk b3Chunk" + to_string(k) + "_ok h" + to_string(k) + "\n";
    out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsB3\n";
    writeFile(outdir + "/CertsB3.lean", out);
    fprintf(stderr, "U-M43 b3=1: 5 t2 + %zu t3 (%zu cut, %d chunks), %lld nodes\n",
            orbsB3T3.size(), cutItems.size(), nChunks, sNodes);

    // NormalizeB3.lean
    string nout = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsB3\n\n"
                  "/-!\n# Precomputed orbit normalization tables for `MixedHub43` (`b₃ = 1`)\n\n"
                  "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeB3\n\n"
                  "open MergedChart Defs CertsB3\n\n";
    // t=2 h10 fold lookup
    nout += "def lookupB3T2_h10 (u v : ℕ) : ℕ × (ℕ × ℕ) :=\n  match u * 32 + v with\n";
    for (auto f : validMFolds) {
      int foundC = -1; pair<int, int> rep{11, 12};
      for (auto r : vector<pair<int, int>>{{11, 12}, {17, 19}}) {
        for (int c = 0; c < 64 && foundC < 0; c++)
          if (mMapEdge(c, r) == f) { foundC = c; rep = r; }
      }
      assert(foundC >= 0);
      nout += "  | " + to_string(f.first * 32 + f.second) + " => (" + to_string(foundC) + ", (" +
              to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    nout += "  | _ => (0, (11, 12))\n\n";
    nout += "theorem lookupB3T2_h10_ok : ∀ f ∈ validMFolds,\n"
            "    let r := lookupB3T2_h10 f.1 f.2\n"
            "    (r.2 = (11, 12) ∨ r.2 = (17, 19)) ∧ normEdge (mAut r.1) r.2 = f := by decide +kernel\n\n";
    // t=2 h17 fold lookup (stabilizer of 17 in mAut)
    nout += "def lookupB3T2_h17 (u v : ℕ) : ℕ × (ℕ × ℕ) :=\n  match u * 32 + v with\n";
    for (auto f : validMFolds) {
      int foundC = -1; pair<int, int> rep{11, 12};
      for (auto r : vector<pair<int, int>>{{11, 12}, {17, 19}, {18, 19}}) {
        for (int c = 0; c < 64 && foundC < 0; c++)
          if (mcAut(c, 17) == 17 && mMapEdge(c, r) == f) { foundC = c; rep = r; }
      }
      assert(foundC >= 0);
      nout += "  | " + to_string(f.first * 32 + f.second) + " => (" + to_string(foundC) + ", (" +
              to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    nout += "  | _ => (0, (11, 12))\n\n";
    nout += "theorem lookupB3T2_h17_ok : ∀ f ∈ validMFolds,\n"
            "    let r := lookupB3T2_h17 f.1 f.2\n"
            "    mAut r.1 17 = 17 ∧ (r.2 = (11, 12) ∨ r.2 = (17, 19) ∨ r.2 = (18, 19)) ∧\n"
            "    normEdge (mAut r.1) r.2 = f := by decide +kernel\n\n";

    // t=3 1h lookup
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblB3_1h) {
        auto [h4, h5, a, b] = key;
        int pk = ((h4 - 10) * 16 + (h5 - 10)) * 256 + (a - 10) * 16 + (b - 10);
        mt[pk] = "(" + to_string(cr.first) + ", " + b3SpecLit(orbsB3T3[cr.second]) + ")";
      }
      nout += "def lookupB3T3_1h (h4 h5 a b : ℕ) : ℕ × B3Spec :=\n";
      emitTwoLevelMatch(nout, "((h4 - 10) * 16 + (h5 - 10)) * 256 + (a - 10) * 16 + (b - 10)",
                        mt, "(0, (10, 17, [], []))", 256);
    }
    nout += "theorem lookupB3T3_1h_ok : ∀ h4 ∈ mparents, ∀ h5 ∈ mparents, h4 ≠ h5 →\n"
            "    ∀ a ∈ mparents, ∀ b ∈ mparents, a < b →\n"
            "    mBranchCov h4 h5 [(a, b)] = 7 → mIsFeas [(h4, 1), (h5, 2)] [(a, b)] [] = true →\n"
            "    let r := lookupB3T3_1h h4 h5 a b\n"
            "    r.2 ∈ orbitsB3T3 ∧ mAut r.1 r.2.1 = h4 ∧ mAut r.1 r.2.2.1 = h5 ∧\n"
            "    mapsEdgeSet (mAut r.1) r.2.2.2.1 [(a, b)] = true ∧ r.2.2.2.2 = [] := by decide +kernel\n\n";

    // t=3 2f lookup
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblB3_2f) {
        auto [h4, h5, i, j] = key;
        int pk = ((h4 - 10) * 16 + (h5 - 10)) * 64 + i * 8 + j;
        mt[pk] = "(" + to_string(cr.first) + ", " + b3SpecLit(orbsB3T3[cr.second]) + ")";
      }
      nout += "def lookupB3T3_2f (h4 h5 i j : ℕ) : ℕ × B3Spec :=\n";
      emitTwoLevelMatch(nout, "((h4 - 10) * 16 + (h5 - 10)) * 64 + i * 8 + j",
                        mt, "(0, (10, 17, [], []))", 64);
    }
    nout += "theorem lookupB3T3_2f_ok : ∀ h4 ∈ mparents, ∀ h5 ∈ mparents, h4 ≠ h5 →\n"
            "    mBranchCov h4 h5 [] = 7 →\n"
            "    ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, i < j →\n"
            "    let fs := [validMFolds.getD i (11, 12), validMFolds.getD j (11, 12)]\n"
            "    mIsFeas [(h4, 1), (h5, 2)] [] fs = true →\n"
            "    let r := lookupB3T3_2f h4 h5 i j\n"
            "    r.2 ∈ orbitsB3T3 ∧ mAut r.1 r.2.1 = h4 ∧ mAut r.1 r.2.2.1 = h5 ∧\n"
            "    r.2.2.2.1 = [] ∧ mapsEdgeSet (mAut r.1) r.2.2.2.2 fs = true := by decide +kernel\n\n";
    nout += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeB3\n";
    writeFile(outdir + "/NormalizeB3.lean", nout);
  }

  // ==================== 3. CertsT2.lean & NormalizeT2.lean ====================
  {
    struct T2Orb { vector<pair<int, int>> hor, folds; };
    vector<T2Orb> orbsT2;
    map<pair<pair<int, int>, pair<int, int>>, pair<int, int>> tblT2_2h1f;
    map<tuple<int, int, int>, pair<int, int>> tblT2_1h3f;
    vector<int> stabT2;
    for (int c = 0; c < 512; c++) if (tcFullAut(c, 18) == 18) stabT2.push_back(c);

    // 2h1f: hor = [(14, 18), e], folds = [f]
    for (auto e : allHor) if (e != make_pair(14, 18)) {
      for (auto f : validFolds) {
        vector<pair<int, int>> hor = {{14, 18}, e};
        sort(hor.begin(), hor.end());
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(43, {{18, 2}}, hor, {f}, E, br)) continue;
        if (tblT2_2h1f.count({e, f})) continue;
        int repIdx = (int)orbsT2.size();
        orbsT2.push_back({hor, {f}});
        for (int c : stabT2) {
          auto ihor = mapList(c, hor);
          auto ifd = mapEdge(c, f);
          if (ihor[0] == make_pair(14, 18)) {
            if (!tblT2_2h1f.count({ihor[1], ifd})) tblT2_2h1f[{ihor[1], ifd}] = {c, repIdx};
          } else if (ihor[1] == make_pair(14, 18)) {
            if (!tblT2_2h1f.count({ihor[0], ifd})) tblT2_2h1f[{ihor[0], ifd}] = {c, repIdx};
          }
        }
      }
    }
    // 1h3f: hor = [(14, 18)], folds = [f1, f2, f3]
    for (int i = 0; i < 12; i++) for (int j = i + 1; j < 12; j++) for (int k = j + 1; k < 12; k++) {
      vector<pair<int, int>> fs = {validFolds[i], validFolds[j], validFolds[k]};
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(43, {{18, 2}}, {{14, 18}}, fs, E, br)) continue;
      if (tblT2_1h3f.count({i, j, k})) continue;
      int repIdx = (int)orbsT2.size();
      orbsT2.push_back({{{14, 18}}, fs});
      for (int c : stabT2) {
        if (mapEdge(c, {14, 18}) != make_pair(14, 18)) continue;
        auto ifs = mapList(c, fs);
        int idx[3]; bool ok = true;
        for (int t = 0; t < 3; t++) {
          auto it = find(validFolds.begin(), validFolds.end(), ifs[t]);
          if (it == validFolds.end()) { ok = false; break; }
          idx[t] = (int)(it - validFolds.begin());
        }
        if (ok && idx[0] < idx[1] && idx[1] < idx[2]) {
          auto key = make_tuple(idx[0], idx[1], idx[2]);
          if (!tblT2_1h3f.count(key)) tblT2_1h3f[key] = {c, repIdx};
        }
      }
    }

    struct T2Item { T2Orb orb; string cs; int nc; };
    vector<T2Item> items;
    long long sNodes = 0;
    for (auto& o : orbsT2) {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(43, {{18, 2}}, o.hor, o.folds, E, br);
      assert(ok);
      U ign = 0; for (int v = 22; v < 43; v++) if (br[v] == 1) ign |= bit(v);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 22, {{18, 5}}, ign, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      items.push_back({o, cs, nc});
    }

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked hub-independent certificates for `MixedHub43` (`b₃ = 0, t = 2`)\n\n"
                 "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT2\n\n"
                 "open Completion TreeChart\n\n"
                 "abbrev T2Spec := List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                 "noncomputable def checkT2Entry (entry : T2Spec × Cert) : Bool :=\n"
                 "  let (hor, folds) := entry.1\n"
                 "  let st := init 43 (TreeChart.E [(18, 2)] hor folds) cl 0 0\n"
                 "  check 43 [] [(18, 5)] entry.2 st.1 st.2.1 st.2.2 &&\n"
                 "  (branchRim 43 [(18, 2)] hor folds 1).all fun p => !mentions entry.2 p\n\n";
    int nChunks = 0;
    size_t pos = 0;
    while (pos < items.size()) {
      int acc = 0; size_t start = pos;
      while (pos < items.size() && (pos == start || (acc + items[pos].nc <= 3500 && pos - start < 40))) {
        acc += items[pos].nc; pos++;
      }
      string cn = "t2Chunk" + to_string(nChunks);
      out += "noncomputable def " + cn + " : List (T2Spec × Cert) := [\n";
      for (size_t i = start; i < pos; i++) {
        out += "  ((" + pairListLit(items[i].orb.hor) + ", " + pairListLit(items[i].orb.folds) + "),\n   " +
               items[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
      }
      out += "def " + cn + "Orbits : List T2Spec := [\n";
      for (size_t i = start; i < pos; i++) {
        out += "  (" + pairListLit(items[i].orb.hor) + ", " + pairListLit(items[i].orb.folds) + ")" +
               (i + 1 < pos ? ",\n" : "]\n\n");
      }
      out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
      out += "theorem " + cn + "_ok : " + cn + ".all checkT2Entry = true := by decide +kernel\n\n";
      nChunks++;
    }
    out += "def orbitsT2 : List T2Spec :=\n  ";
    for (int k = 0; k < nChunks; k++) out += (k ? " ++ " : "") + string("t2Chunk") + to_string(k) + "Orbits";
    out += "\n\n";
    out += "private theorem refuted_of_chunk {xs : List (T2Spec × Cert)}\n"
           "    (hok : xs.all checkT2Entry = true) {s : T2Spec} (hs : s ∈ xs.map Prod.fst)\n"
           "    (p : ℕ) (hp : p ∈ branchRim 43 [(18, 2)] s.1 s.2 1) :\n"
           "    Refuted 43 [(18, 5), (p, 4)] (init 43 (TreeChart.E [(18, 2)] s.1 s.2) cl 0 0) := by\n"
           "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
           "  have he := List.all_eq_true.mp hok _ hmem\n"
           "  dsimp only [checkT2Entry, init] at he\n"
           "  simp only [Bool.and_eq_true] at he\n"
           "  have hnm : mentions c p = false := by simpa using List.all_eq_true.mp he.2 p hp\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ (check_add_second _ _ _ hnm he.1)\n\n";
    out += "theorem refuted_t2 (s : T2Spec) (hs : s ∈ orbitsT2)\n"
           "    (p : ℕ) (hp : p ∈ branchRim 43 [(18, 2)] s.1 s.2 1) :\n"
           "    Refuted 43 [(18, 5), (p, 4)] (init 43 (TreeChart.E [(18, 2)] s.1 s.2) cl 0 0) := by\n"
           "  simp only [orbitsT2, List.mem_append] at hs\n";
    string pat = "h0";
    for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    out += "  rcases hs with " + pat + "\n";
    for (int k = 0; k < nChunks; k++)
      out += "  · rw [t2Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
             "; exact refuted_of_chunk t2Chunk" + to_string(k) + "_ok h" + to_string(k) + " p hp\n";
    out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT2\n";
    writeFile(outdir + "/CertsT2.lean", out);
    fprintf(stderr, "U-M43 t2: %zu orbits (%d chunks), %lld nodes\n", orbsT2.size(), nChunks, sNodes);

    // NormalizeT2.lean
    string nout = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT2\n\n"
                  "/-!\n# Precomputed orbit normalization tables for `MixedHub43` (`b₃ = 0, t = 2`)\n\n"
                  "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT2\n\n"
                  "open RootedTree TreeChart Defs CertsT2\n\n";
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblT2_2h1f) {
        auto [e, f] = key;
        int pk = ((e.first - 10) * 16 + (e.second - 10)) * 256 + (f.first - 10) * 16 + (f.second - 10);
        auto& o = orbsT2[cr.second];
        mt[pk] = "(" + to_string(cr.first) + ", (" + pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
      }
      nout += "def lookupT2_2h1f (a b u v : ℕ) : ℕ × T2Spec :=\n";
      emitTwoLevelMatch(nout, "((a - 10) * 16 + (b - 10)) * 256 + (u - 10) * 16 + (v - 10)",
                        mt, "(0, ([], []))", 256);
    }
    nout += "theorem lookupT2_2h1f_ok : ∀ a ∈ parents, ∀ b ∈ parents, a < b → (a, b) ≠ (14, 18) →\n"
            "    ∀ f ∈ validFolds, isFeas [(18, 2)] [(14, 18), (a, b)] [f] = true →\n"
            "    let r := lookupT2_2h1f a b f.1 f.2\n"
            "    r.1 < 512 ∧ fullAut r.1 18 = 18 ∧ r.2 ∈ orbitsT2 ∧\n"
            "    mapsEdgeSet (fullAut r.1) r.2.1 [(14, 18), (a, b)] = true ∧\n"
            "    mapsEdgeSet (fullAut r.1) r.2.2 [f] = true := by decide +kernel\n\n";
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblT2_1h3f) {
        auto [i, j, k] = key;
        auto& o = orbsT2[cr.second];
        mt[i * 144 + j * 12 + k] = "(" + to_string(cr.first) + ", (" + pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
      }
      nout += "def lookupT2_1h3f (i j k : ℕ) : ℕ × T2Spec :=\n";
      emitTwoLevelMatch(nout, "i * 144 + j * 12 + k", mt, "(0, ([], []))", 144);
    }
    nout += "theorem lookupT2_1h3f_ok : ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, ∀ k ∈ List.range 12,\n"
            "    i < j → j < k →\n"
            "    let fs := [validFolds.getD i (10, 12), validFolds.getD j (10, 12), validFolds.getD k (10, 12)]\n"
            "    isFeas [(18, 2)] [(14, 18)] fs = true →\n"
            "    let r := lookupT2_1h3f i j k\n"
            "    r.1 < 512 ∧ fullAut r.1 18 = 18 ∧ r.2 ∈ orbitsT2 ∧\n"
            "    mapsEdgeSet (fullAut r.1) r.2.1 [(14, 18)] = true ∧\n"
            "    mapsEdgeSet (fullAut r.1) r.2.2 fs = true := by decide +kernel\n\n";
    nout += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT2\n";
    writeFile(outdir + "/NormalizeT2.lean", nout);
  }

  // ==================== 4. CertsT3_*.lean & NormalizeT3_*.lean ====================
  {
    struct T3Orb { vector<pair<int, int>> hor, folds; };
    vector<T3Orb> orbsT3;
    vector<int> stabT3;
    for (int c = 0; c < 512; c++)
      if (tcFullAut(c, 14) == 14 && tcFullAut(c, 18) == 18) stabT3.push_back(c);

    map<tuple<int, int, int, int>, pair<int, int>> tblT3_1h4f;
    map<tuple<int, int, int>, pair<int, int>> tblT3_2h2f;
    map<pair<int, int>, pair<int, int>> tblT3_3h0f;

    auto idxEdge = [&](pair<int, int> e) -> int {
      auto it = find(allHorT3.begin(), allHorT3.end(), e);
      return it == allHorT3.end() ? -1 : (int)(it - allHorT3.begin());
    };
    auto idxFold = [&](pair<int, int> f) -> int {
      auto it = find(foldsBC.begin(), foldsBC.end(), f);
      return it == foldsBC.end() ? -1 : (int)(it - foldsBC.begin());
    };

    // 1h4f
    for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++)
      for (int k = j + 1; k < 8; k++) for (int l = k + 1; l < 8; l++) {
        vector<pair<int, int>> fs = {foldsBC[i], foldsBC[j], foldsBC[k], foldsBC[l]};
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(43, {{14, 1}, {18, 2}}, {{10, 14}}, fs, E, br)) continue;
        if (tblT3_1h4f.count({i, j, k, l})) continue;
        int repIdx = (int)orbsT3.size();
        orbsT3.push_back({{{10, 14}}, fs});
        for (int c : stabT3) {
          if (mapEdge(c, {10, 14}) != make_pair(10, 14)) continue;
          auto ifs = mapList(c, fs);
          int id[4]; bool ok = true;
          for (int t = 0; t < 4; t++) { id[t] = idxFold(ifs[t]); if (id[t] < 0) { ok = false; break; } }
          if (ok && id[0] < id[1] && id[1] < id[2] && id[2] < id[3]) {
            auto key = make_tuple(id[0], id[1], id[2], id[3]);
            if (!tblT3_1h4f.count(key)) tblT3_1h4f[key] = {c, repIdx};
          }
        }
      }
    // 2h2f
    for (int ei = 0; ei < (int)allHorT3.size(); ei++)
      for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
        vector<pair<int, int>> hor = {{10, 14}, allHorT3[ei]};
        sort(hor.begin(), hor.end());
        vector<pair<int, int>> fs = {foldsBC[i], foldsBC[j]};
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(43, {{14, 1}, {18, 2}}, hor, fs, E, br)) continue;
        if (tblT3_2h2f.count({ei, i, j})) continue;
        int repIdx = (int)orbsT3.size();
        orbsT3.push_back({hor, fs});
        for (int c : stabT3) {
          auto ihor = mapList(c, hor);
          auto ifs = mapList(c, fs);
          int ii = idxFold(ifs[0]), jj = idxFold(ifs[1]);
          if (ii < 0 || jj < 0 || ii >= jj) continue;
          pair<int, int> other;
          if (ihor[0] == make_pair(10, 14)) other = ihor[1];
          else if (ihor[1] == make_pair(10, 14)) other = ihor[0];
          else continue;
          int oei = idxEdge(other);
          if (oei >= 0) {
            auto key = make_tuple(oei, ii, jj);
            if (!tblT3_2h2f.count(key)) tblT3_2h2f[key] = {c, repIdx};
          }
        }
      }
    // 3h0f
    for (int ei = 0; ei < (int)allHorT3.size(); ei++)
      for (int ej = ei + 1; ej < (int)allHorT3.size(); ej++) {
        vector<pair<int, int>> hor = {{10, 14}, allHorT3[ei], allHorT3[ej]};
        sort(hor.begin(), hor.end());
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(43, {{14, 1}, {18, 2}}, hor, {}, E, br)) continue;
        if (tblT3_3h0f.count({ei, ej})) continue;
        int repIdx = (int)orbsT3.size();
        orbsT3.push_back({hor, {}});
        for (int c : stabT3) {
          auto ihor = mapList(c, hor);
          vector<int> others;
          bool has1014 = false;
          for (auto e : ihor) {
            if (e == make_pair(10, 14)) has1014 = true;
            else { int idx = idxEdge(e); if (idx >= 0) others.push_back(idx); }
          }
          if (has1014 && others.size() == 2) {
            sort(others.begin(), others.end());
            if (others[0] < others[1] && !tblT3_3h0f.count({others[0], others[1]}))
              tblT3_3h0f[{others[0], others[1]}] = {c, repIdx};
          }
        }
      }

    struct T3Item { T3Orb orb; string cs; int nc; };
    vector<T3Item> baseItems, realItems;
    long long sNodes = 0;
    for (auto& o : orbsT3) {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(43, {{14, 1}, {18, 2}}, o.hor, o.folds, E, br);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChartBest(43, E, 22, {{14, 4}, {18, 5}}, 0, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      if (nc == 1) baseItems.push_back({o, cs, nc});
      else realItems.push_back({o, cs, nc});
    }

    auto emitT3File = [&](const string& modName, const string& prefix, const vector<T3Item>& vec,
                          int maxChunkNodes, int maxChunkItems,
                          map<pair<vector<pair<int,int>>, vector<pair<int,int>>>, string>& chunkMap) {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                   "/-!\n# Kernel-checked certificates for `MixedHub43` (`b₃ = 0, t = 3`, `" + modName + "`)\n\n"
                   "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43." + modName + "\n\n"
                   "open Completion TreeChart\n\n"
                   "abbrev T3Spec := List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                   "noncomputable def checkT3Entry (entry : T3Spec × Cert) : Bool :=\n"
                   "  let (hor, folds) := entry.1\n"
                   "  let st := init 43 (TreeChart.E [(14, 1), (18, 2)] hor folds) cl 0 0\n"
                   "  check 43 [] [(14, 4), (18, 5)] entry.2 st.1 st.2.1 st.2.2\n\n";
      int nChunks = 0;
      size_t pos = 0;
      while (pos < vec.size()) {
        int acc = 0; size_t start = pos;
        while (pos < vec.size() && (pos == start || (acc + vec[pos].nc <= maxChunkNodes && (int)(pos - start) < maxChunkItems))) {
          acc += vec[pos].nc; pos++;
        }
        string cn = prefix + "Chunk" + to_string(nChunks);
        out += "noncomputable def " + cn + " : List (T3Spec × Cert) := [\n";
        for (size_t i = start; i < pos; i++) {
          out += "  ((" + pairListLit(vec[i].orb.hor) + ", " + pairListLit(vec[i].orb.folds) + "),\n   " +
                 vec[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
        }
        out += "def " + cn + "Orbits : List T3Spec := [\n";
        for (size_t i = start; i < pos; i++) {
          chunkMap[{vec[i].orb.hor, vec[i].orb.folds}] = modName + "." + cn + "Orbits";
          out += "  (" + pairListLit(vec[i].orb.hor) + ", " + pairListLit(vec[i].orb.folds) + ")" +
                 (i + 1 < pos ? ",\n" : "]\n\n");
        }
        out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
        out += "theorem " + cn + "_ok : " + cn + ".all checkT3Entry = true := by decide +kernel\n\n";
        nChunks++;
      }
      out += "def orbits : List T3Spec :=\n  ";
      for (int k = 0; k < nChunks; k++) out += (k ? " ++ " : "") + prefix + "Chunk" + to_string(k) + "Orbits";
      if (nChunks == 0) out += "[]";
      out += "\n\n";
      out += "private theorem refuted_of_chunk {xs : List (T3Spec × Cert)}\n"
             "    (hok : xs.all checkT3Entry = true) {s : T3Spec} (hs : s ∈ xs.map Prod.fst) :\n"
             "    Refuted 43 [(14, 4), (18, 5)] (init 43 (TreeChart.E [(14, 1), (18, 2)] s.1 s.2) cl 0 0) := by\n"
             "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
             "  have he := List.all_eq_true.mp hok _ hmem\n"
             "  dsimp only [checkT3Entry, init] at he\n"
             "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n";
      out += "theorem refuted (s : T3Spec) (hs : s ∈ orbits) :\n"
             "    Refuted 43 [(14, 4), (18, 5)] (init 43 (TreeChart.E [(14, 1), (18, 2)] s.1 s.2) cl 0 0) := by\n"
             "  simp only [orbits, List.mem_append] at hs\n";
      string pat = "h0";
      for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
      out += "  rcases hs with " + pat + "\n";
      for (int k = 0; k < nChunks; k++)
        out += "  · rw [" + prefix + "Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
               "; exact refuted_of_chunk " + prefix + "Chunk" + to_string(k) + "_ok h" + to_string(k) + "\n";
      out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub43." + modName + "\n";
      writeFile(outdir + "/" + modName + ".lean", out);
    };

    size_t mid = realItems.size() / 2;
    vector<T3Item> real0(realItems.begin(), realItems.begin() + mid);
    vector<T3Item> real1(realItems.begin() + mid, realItems.end());
    map<pair<vector<pair<int,int>>, vector<pair<int,int>>>, string> chunkMap;
    emitT3File("CertsT3_Base", "base", baseItems, 1000, 40, chunkMap);
    emitT3File("CertsT3_00", "t3a", real0, 3500, 40, chunkMap);
    emitT3File("CertsT3_01", "t3b", real1, 3500, 40, chunkMap);

    // Collect distinct chunk names for O(1) indexed membership in CertsT3
    vector<string> chunkNames;
    map<string, int> chunkIdOf;
    for (auto& [sp, nm] : chunkMap) {
      if (!chunkIdOf.count(nm)) { chunkIdOf[nm] = (int)chunkNames.size(); chunkNames.push_back(nm); }
    }

    // CertsT3.lean assembly
    string asmOut = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT3_Base\n"
                    "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT3_00\n"
                    "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT3_01\n\n"
                    "/-!\n# Assembly of `MixedHub43` (`b₃ = 0, t = 3`) certificates\n\n"
                    "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                    "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT3\n\n"
                    "open Completion TreeChart\n\n"
                    "abbrev T3Spec := List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                    "def orbitsT3 : List T3Spec :=\n"
                    "  CertsT3_Base.orbits ++ CertsT3_00.orbits ++ CertsT3_01.orbits\n\n"
                    "def chunkOf (id : ℕ) : List T3Spec :=\n  match id with\n";
    for (size_t k = 0; k < chunkNames.size(); k++)
      asmOut += "  | " + to_string(k) + " => " + chunkNames[k] + "\n";
    asmOut += "  | _ => []\n\n"
              "theorem mem_orbitsT3_of_chunk (id : ℕ) {s : T3Spec} (h : s ∈ chunkOf id) : s ∈ orbitsT3 := by\n"
              "  simp only [orbitsT3, CertsT3_Base.orbits, CertsT3_00.orbits, CertsT3_01.orbits, List.mem_append]\n"
              "  match id, h with\n";
    for (size_t k = 0; k < chunkNames.size(); k++)
      asmOut += "  | " + to_string(k) + ", h => simp only [chunkOf] at h; simp [h]\n";
    asmOut += "  | _ + " + to_string(chunkNames.size()) + ", h => simp [chunkOf] at h\n\n"
              "theorem refuted_t3 (s : T3Spec) (hs : s ∈ orbitsT3) :\n"
              "    Refuted 43 [(14, 4), (18, 5)] (init 43 (TreeChart.E [(14, 1), (18, 2)] s.1 s.2) cl 0 0) := by\n"
              "  simp only [orbitsT3, List.mem_append] at hs\n"
              "  rcases hs with (h | h) | h\n"
              "  · exact CertsT3_Base.refuted s h\n"
              "  · exact CertsT3_00.refuted s h\n"
              "  · exact CertsT3_01.refuted s h\n\n"
              "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT3\n";
    writeFile(outdir + "/CertsT3.lean", asmOut);
    fprintf(stderr, "U-M43 t3: %zu total (%zu base + %zu real, %zu chunks), %lld nodes\n",
            orbsT3.size(), baseItems.size(), realItems.size(), chunkNames.size(), sNodes);

    auto cidFor = [&](const T3Orb& o) -> int {
      auto it = chunkMap.find({o.hor, o.folds});
      assert(it != chunkMap.end());
      return chunkIdOf[it->second];
    };

    // NormalizeT3_A.lean (1h4f + 2h2f, noncomputable lookups + O(40) chunk membership + sliced checks)
    string na = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT3\n\n"
                "/-!\n# Precomputed orbit normalization tables for `MixedHub43` (`t = 3`, `1h4f` & `2h2f`)\n\n"
                "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT3_A\n\n"
                "open RootedTree TreeChart Defs CertsT3\n\n";
    na += "noncomputable def lookupT3_1h4f (i j k l : ℕ) : (ℕ × ℕ) × T3Spec :=\n"
          "  match ((i * 8 + j) * 8 + k) * 8 + l with\n";
    for (auto& [key, cr] : tblT3_1h4f) {
      auto [i, j, k, l] = key;
      auto& o = orbsT3[cr.second];
      na += "  | " + to_string(((i * 8 + j) * 8 + k) * 8 + l) + " => ((" + to_string(cr.first) + ", " +
            to_string(cidFor(o)) + "), (" + pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))\n";
    }
    na += "  | _ => ((0, 0), ([], []))\n\n";
    na += "theorem lookupT3_1h4f_ok : ∀ i ∈ List.range 8, ∀ j ∈ List.range 8,\n"
          "    ∀ k ∈ List.range 8, ∀ l ∈ List.range 8, i < j → j < k → k < l →\n"
          "    let fs := [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16),\n"
          "               foldsBC.getD k (14, 16), foldsBC.getD l (14, 16)]\n"
          "    isFeas [(14, 1), (18, 2)] [(10, 14)] fs = true →\n"
          "    let r := lookupT3_1h4f i j k l\n"
          "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
          "    r.2 ∈ chunkOf r.1.2 ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14)] = true ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.2 fs = true := by decide +kernel\n\n";

    {
      map<int, string> mt;
      for (auto& [key, cr] : tblT3_2h2f) {
        auto [ei, i, j] = key;
        auto& o = orbsT3[cr.second];
        mt[ei * 64 + i * 8 + j] = "((" + to_string(cr.first) + ", " + to_string(cidFor(o)) + "), (" +
                                  pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
      }
      na += "noncomputable def lookupT3_2h2f (ei i j : ℕ) : (ℕ × ℕ) × T3Spec :=\n";
      emitTwoLevelMatch(na, "ei * 64 + i * 8 + j", mt, "((0, 0), ([], []))", 64);
    }
    for (int s = 0; s < 4; s++) {
      int lo = s * 16, hi = min(61, (s + 1) * 16);
      na += "private theorem lookupT3_2h2f_ok_" + to_string(s) + " : ∀ ei ∈ (List.range " + to_string(hi - lo) +
            ").map (· + " + to_string(lo) + "),\n"
            "    ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, i < j →\n"
            "    let e := allHorT3.getD ei (10, 11)\n"
            "    let fs := [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)]\n"
            "    isFeas [(14, 1), (18, 2)] [(10, 14), e] fs = true →\n"
            "    let r := lookupT3_2h2f ei i j\n"
            "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
            "    r.2 ∈ chunkOf r.1.2 ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), e] = true ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.2 fs = true := by decide +kernel\n\n";
    }
    na += "theorem lookupT3_2h2f_ok (ei : ℕ) (hei : ei < 61) (i j : ℕ) (hi : i < 8) (hj : j < 8) (hij : i < j)\n"
          "    (hf : isFeas [(14, 1), (18, 2)] [(10, 14), allHorT3.getD ei (10, 11)]\n"
          "      [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)] = true) :\n"
          "    let r := lookupT3_2h2f ei i j\n"
          "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
          "    r.2 ∈ orbitsT3 ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), allHorT3.getD ei (10, 11)] = true ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.2 [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)] = true := by\n"
          "  have hi' : i ∈ List.range 8 := List.mem_range.mpr hi\n"
          "  have hj' : j ∈ List.range 8 := List.mem_range.mpr hj\n"
          "  have hsub : (lookupT3_2h2f ei i j).1.1 < 512 ∧ fullAut (lookupT3_2h2f ei i j).1.1 14 = 14 ∧\n"
          "      fullAut (lookupT3_2h2f ei i j).1.1 18 = 18 ∧\n"
          "      (lookupT3_2h2f ei i j).2 ∈ chunkOf (lookupT3_2h2f ei i j).1.2 ∧\n"
          "      mapsEdgeSet (fullAut (lookupT3_2h2f ei i j).1.1) (lookupT3_2h2f ei i j).2.1\n"
          "        [(10, 14), allHorT3.getD ei (10, 11)] = true ∧\n"
          "      mapsEdgeSet (fullAut (lookupT3_2h2f ei i j).1.1) (lookupT3_2h2f ei i j).2.2\n"
          "        [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)] = true := by\n"
          "    by_cases h0 : ei < 16\n"
          "    · exact lookupT3_2h2f_ok_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr h0, by omega⟩) i hi' j hj' hij hf\n"
          "    · by_cases h1 : ei < 32\n"
          "      · exact lookupT3_2h2f_ok_1 ei (List.mem_map.mpr ⟨ei - 16, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hf\n"
          "      · by_cases h2 : ei < 48\n"
          "        · exact lookupT3_2h2f_ok_2 ei (List.mem_map.mpr ⟨ei - 32, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hf\n"
          "        · exact lookupT3_2h2f_ok_3 ei (List.mem_map.mpr ⟨ei - 48, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hf\n"
          "  exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, mem_orbitsT3_of_chunk _ hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩\n\n"
          "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT3_A\n";
    writeFile(outdir + "/NormalizeT3_A.lean", na);

    // NormalizeT3_B.lean (3h0f, noncomputable lookup + O(40) chunk membership + sliced checks)
    string nb = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.CertsT3\n\n"
                "/-!\n# Precomputed orbit normalization table for `MixedHub43` (`t = 3`, `3h0f`)\n\n"
                "Generated by `certgen.cpp U-M43`; do not edit by hand.\n-/\n\n"
                "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT3_B\n\n"
                "open RootedTree TreeChart Defs CertsT3\n\n";
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblT3_3h0f) {
        auto [ei, ej] = key;
        auto& o = orbsT3[cr.second];
        mt[ei * 64 + ej] = "((" + to_string(cr.first) + ", " + to_string(cidFor(o)) + "), (" +
                           pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
      }
      nb += "noncomputable def lookupT3_3h0f (ei ej : ℕ) : (ℕ × ℕ) × T3Spec :=\n";
      emitTwoLevelMatch(nb, "ei * 64 + ej", mt, "((0, 0), ([], []))", 64);
    }
    for (int s = 0; s < 4; s++) {
      int lo = s * 16, hi = min(61, (s + 1) * 16);
      nb += "private theorem lookupT3_3h0f_ok_" + to_string(s) + " : ∀ ei ∈ (List.range " + to_string(hi - lo) +
            ").map (· + " + to_string(lo) + "), ∀ ej ∈ List.range 61, ei < ej →\n"
            "    let e₁ := allHorT3.getD ei (10, 11)\n"
            "    let e₂ := allHorT3.getD ej (10, 11)\n"
            "    isFeas [(14, 1), (18, 2)] [(10, 14), e₁, e₂] [] = true →\n"
            "    let r := lookupT3_3h0f ei ej\n"
            "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
            "    r.2 ∈ chunkOf r.1.2 ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), e₁, e₂] = true ∧\n"
            "    r.2.2 = [] := by decide +kernel\n\n";
    }
    nb += "theorem lookupT3_3h0f_ok (ei ej : ℕ) (hei : ei < 61) (hej : ej < 61) (hij : ei < ej)\n"
          "    (hf : isFeas [(14, 1), (18, 2)] [(10, 14), allHorT3.getD ei (10, 11), allHorT3.getD ej (10, 11)] [] = true) :\n"
          "    let r := lookupT3_3h0f ei ej\n"
          "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
          "    r.2 ∈ orbitsT3 ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), allHorT3.getD ei (10, 11), allHorT3.getD ej (10, 11)] = true ∧\n"
          "    r.2.2 = [] := by\n"
          "  have hej' : ej ∈ List.range 61 := List.mem_range.mpr hej\n"
          "  have hsub : (lookupT3_3h0f ei ej).1.1 < 512 ∧ fullAut (lookupT3_3h0f ei ej).1.1 14 = 14 ∧\n"
          "      fullAut (lookupT3_3h0f ei ej).1.1 18 = 18 ∧\n"
          "      (lookupT3_3h0f ei ej).2 ∈ chunkOf (lookupT3_3h0f ei ej).1.2 ∧\n"
          "      mapsEdgeSet (fullAut (lookupT3_3h0f ei ej).1.1) (lookupT3_3h0f ei ej).2.1\n"
          "        [(10, 14), allHorT3.getD ei (10, 11), allHorT3.getD ej (10, 11)] = true ∧\n"
          "      (lookupT3_3h0f ei ej).2.2 = [] := by\n"
          "    by_cases h0 : ei < 16\n"
          "    · exact lookupT3_3h0f_ok_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr h0, by omega⟩) ej hej' hij hf\n"
          "    · by_cases h1 : ei < 32\n"
          "      · exact lookupT3_3h0f_ok_1 ei (List.mem_map.mpr ⟨ei - 16, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
          "      · by_cases h2 : ei < 48\n"
          "        · exact lookupT3_3h0f_ok_2 ei (List.mem_map.mpr ⟨ei - 32, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
          "        · exact lookupT3_3h0f_ok_3 ei (List.mem_map.mpr ⟨ei - 48, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
          "  exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, mem_orbitsT3_of_chunk _ hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩\n\n"
          "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.NormalizeT3_B\n";
    writeFile(outdir + "/NormalizeT3_B.lean", nb);
  }
  fprintf(stderr, "U-M43 GRAND TOTAL: %lld nodes\n", totalNodes);
}

// ---------------------------------------------------------------------------
// Universal generator for MixedHub41 (`U-M41`)
// ---------------------------------------------------------------------------

static bool buildL2Chart(bool mode, const vector<pair<int, int>>& near,
                         const vector<pair<int, int>>& hor,
                         const vector<pair<int, int>>& folds,
                         vector<pair<int, int>>& EOut, vector<int>& brOut) {
  EOut.clear();
  for (int i = 1; i <= 3; i++) EOut.push_back({0, i});
  for (int i = 4; i < 10; i++) EOut.push_back({1 + (i - 4) / 2, i});
  int par[10], br[10];
  if (!mode) {
    EOut.push_back({4, 5});
    int p[10] = {4, 5, 6, 6, 7, 7, 8, 8, 9, 9};
    for (int i = 0; i < 10; i++) { par[i] = p[i]; br[i] = 1 + (p[i] - 4) / 2; }
  } else {
    EOut.push_back({4, 6});
    int p[10] = {4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
    for (int i = 0; i < 10; i++) { par[i] = p[i]; br[i] = 1 + (p[i] - 4) / 2; }
  }
  for (int i = 0; i < 10; i++) EOut.push_back({par[i], 10 + i});
  int cap[20] = {0};
  for (int i = 10; i < 20; i++) cap[i] = 2;
  for (auto [u, ex] : near) cap[u] += ex;
  for (auto [a, b] : hor) {
    if (a == b) return false;
    cap[a]--; cap[b]--;
    EOut.push_back({a, b});
  }
  for (int i = 10; i < 20; i++) if (cap[i] < 0) return false;
  brOut.assign(41, 0);
  int v = 20;
  for (auto [a, b] : folds) {
    if (cap[a] <= 0 || cap[b] <= 0) return false;
    cap[a]--; cap[b]--;
    if (v >= 41) return false;
    EOut.push_back({a, v}); EOut.push_back({b, v});
    brOut[v] = br[a - 10];
    v++;
  }
  for (int i = 10; i < 20; i++) {
    for (int c = 0; c < cap[i]; c++) {
      if (v >= 41) return false;
      EOut.push_back({i, v});
      brOut[v] = br[i - 10];
      v++;
    }
  }
  return v == 41;
}

static int l2AutC(bool mode, int code, int i) {
  if (!mode) {
    if (code & 1) { if (i == 4) i = 5; else if (i == 5) i = 4; else if (i == 10) i = 11; else if (i == 11) i = 10; }
    if (code & 2) {
      if (i == 2) i = 3; else if (i == 3) i = 2;
      else if (i >= 6 && i <= 7) i += 2; else if (i >= 8 && i <= 9) i -= 2;
      else if (i >= 12 && i <= 15) i += 4; else if (i >= 16 && i <= 19) i -= 4;
    }
    if (code & 4) { if (i == 6) i = 7; else if (i == 7) i = 6; else if (i >= 12 && i <= 13) i += 2; else if (i >= 14 && i <= 15) i -= 2; }
    if (code & 8) { if (i == 8) i = 9; else if (i == 9) i = 8; else if (i >= 16 && i <= 17) i += 2; else if (i >= 18 && i <= 19) i -= 2; }
    if (code & 16) { if (i == 12) i = 13; else if (i == 13) i = 12; }
    if (code & 32) { if (i == 14) i = 15; else if (i == 15) i = 14; }
    if (code & 64) { if (i == 16) i = 17; else if (i == 17) i = 16; }
    if (code & 128) { if (i == 18) i = 19; else if (i == 19) i = 18; }
    return i;
  } else {
    if (code & 1) {
      switch (i) {
        case 1: i = 2; break; case 2: i = 1; break;
        case 4: i = 6; break; case 6: i = 4; break;
        case 5: i = 7; break; case 7: i = 5; break;
        case 10: i = 13; break; case 13: i = 10; break;
        case 11: i = 14; break; case 14: i = 11; break;
        case 12: i = 15; break; case 15: i = 12; break;
        default: break;
      }
    }
    if (code & 2) { if (i == 11) i = 12; else if (i == 12) i = 11; }
    if (code & 4) { if (i == 14) i = 15; else if (i == 15) i = 14; }
    if (code & 8) { if (i == 8) i = 9; else if (i == 9) i = 8; else if (i >= 16 && i <= 17) i += 2; else if (i >= 18 && i <= 19) i -= 2; }
    if (code & 16) { if (i == 16) i = 17; else if (i == 17) i = 16; }
    if (code & 32) { if (i == 18) i = 19; else if (i == 19) i = 18; }
    return i;
  }
}

static bool hasDisjointFoldsU(const vector<pair<int, int>>& folds, const function<int(int)>& brOf) {
  for (size_t i = 0; i < folds.size(); i++)
    for (size_t j = i + 1; j < folds.size(); j++)
      if (brOf(folds[i].first) == brOf(folds[j].first)) {
        auto [a, b] = folds[i]; auto [c, d] = folds[j];
        if (a != c && a != d && b != c && b != d) return true;
      }
  return false;
}

static void runUM41(const string& outdir) {
  long long totalNodes = 0;
  auto mkP = [](int a, int b) -> pair<int, int> { return a <= b ? make_pair(a, b) : make_pair(b, a); };
  auto mapEdge = [&](int code, pair<int, int> e) -> pair<int, int> {
    return mkP(tcFullAut(code, e.first), tcFullAut(code, e.second));
  };
  auto mapList = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mapEdge(code, e));
    sort(r.begin(), r.end());
    return r;
  };
  auto mMapEdge = [&](int code, pair<int, int> e) -> pair<int, int> {
    return mkP(mcAut(code, e.first), mcAut(code, e.second));
  };
  auto mMapList = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mMapEdge(code, e));
    sort(r.begin(), r.end());
    return r;
  };
  auto mLabelMask = [](int u) -> int {
    if (u == 10) return 3;
    if (u < 14) return 1;
    if (u < 17) return 2;
    return 4;
  };

  vector<pair<int, int>> allHor, validFolds, foldsA, foldsB, foldsC, foldsAC, foldsBC;
  vector<pair<int, int>> horNoC, horCross, horNoAC, horT2_41, horT3_41;
  for (int i = 10; i < 22; i++) for (int j = i + 1; j < 22; j++) {
    pair<int, int> e{i, j};
    allHor.push_back(e);
    if ((i - 10) / 4 == (j - 10) / 4 && (i - 10) / 2 != (j - 10) / 2) {
      validFolds.push_back(e);
      if (i < 14) { foldsA.push_back(e); foldsAC.push_back(e); }
      else if (i < 18) { foldsB.push_back(e); foldsBC.push_back(e); }
      else { foldsC.push_back(e); foldsAC.push_back(e); foldsBC.push_back(e); }
    }
    if (!(18 <= i)) horNoC.push_back(e);
    if ((i - 10) / 4 != (j - 10) / 4) horCross.push_back(e);
    if (!(i < 14 && j < 14) && !(18 <= i)) horNoAC.push_back(e);
    if (!(i < 14 && j < 14) && !(14 <= i && j < 18) && e != make_pair(14, 18) && !(j == 18 && i < 18))
      horT2_41.push_back(e);
    if (!(i < 14 && j < 14) && !(i < 14 && (j == 14 || j == 18)))
      horT3_41.push_back(e);
  }
  int mPar[11] = {4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
  int mBr[11]  = {-1, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2};
  vector<pair<int, int>> mAllHor, validMFolds;
  for (int i = 0; i < 11; i++) for (int j = i + 1; j < 11; j++) {
    mAllHor.push_back({10 + i, 10 + j});
    if (mBr[i] >= 0 && mBr[i] == mBr[j] && mPar[i] != mPar[j])
      validMFolds.push_back({10 + i, 10 + j});
  }
  auto mBranchOfRim = [&](const vector<pair<int, int>>& near, const vector<pair<int, int>>& hor,
                          const vector<pair<int, int>>& folds, vector<int>& rimBr) -> bool {
    int cap[21] = {0}; cap[10] = 1; for (int i = 11; i < 21; i++) cap[i] = 2;
    for (auto [u, ex] : near) cap[u] += ex;
    for (auto [a, b] : hor) { cap[a]--; cap[b]--; }
    for (int i = 10; i < 21; i++) if (cap[i] < 0) return false;
    rimBr.assign(41, 0); int v = 21;
    for (auto [a, b] : folds) {
      if (cap[a] <= 0 || cap[b] <= 0) return false;
      cap[a]--; cap[b]--;
      if (v >= 41) return false;
      rimBr[v++] = mLabelMask(a);
    }
    for (int i = 10; i < 21; i++)
      for (int c = 0; c < cap[i]; c++) { if (v >= 41) return false; rimBr[v++] = mLabelMask(i); }
    return v == 41;
  };

  // ==================== 1a. CertsT0_M.lean, CertsT0_M22a.lean, CertsT0_M22b.lean ====================
  {
    long long sNodes = 0;
    U ignAll = 0; for (int v = 21; v < 41; v++) ignAll |= bit(v);
    vector<pair<int, int>> E1, E2;
    assert(buildMergedChart(41, {}, {}, {{11, 12}}, E1));
    assert(buildMergedChart(41, {}, {}, {{17, 19}}, E2));

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for `MixedHub41` (`t = 0, b₃ = 1`)\n\n"
                 "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_M\n\n"
                 "open Completion MergedChart MixedHub41.Defs\n\n"
                 "def rimNo2122 : List ℕ := (mAllRim 41).filter fun v => v != 21 && v != 22\n\n";
    // fold (11, 12): universal over all rim
    {
      int nc = 0;
      int rt = solveUniversalChartBest(41, E1, 21, {}, ignAll, 8, nc);
      sNodes += nc; totalNodes += nc;
      string initExpr = "(init 41 (MergedChart.E [] [] [(11, 12)]) mcl 0 0)";
      emitTwoHubUniversal(out, "ref_11_12", 41, 4, 5, initExpr, "(mAllRim 41)", 0, 0, rt);
    }
    // fold (17, 19): bulk (neither hub in {21, 22})
    {
      int nc = 0;
      int rt = solveUniversalChartBest(41, E2, 21, {}, ignAll & ~bit(21) & ~bit(22), 8, nc);
      sNodes += nc; totalNodes += nc;
      string initExpr = "(init 41 (MergedChart.E [] [] [(17, 19)]) mcl 0 0)";
      emitTwoHubUniversal(out, "ref_17_19_bulk", 41, 4, 5, initExpr, "rimNo2122", 0, 0, rt);
    }
    // fold (17, 19): (21, 22) in both orders
    {
      string initExpr = "(init 41 (MergedChart.E [] [] [(17, 19)]) mcl 0 0)";
      int nc = 0;
      int rt1 = solveUniversalChartBest(41, E2, 21, {{21, 4}, {22, 5}}, 0, 16, nc);
      sNodes += nc; totalNodes += nc;
      emitConcreteTwoHub(out, "ref_17_19_21_22_45", 41, 21, 4, 22, 5, initExpr, rt1);
      int rt2 = solveUniversalChartBest(41, E2, 21, {{21, 5}, {22, 4}}, 0, 16, nc);
      sNodes += nc; totalNodes += nc;
      emitConcreteTwoHub(out, "ref_17_19_21_22_54", 41, 21, 5, 22, 4, initExpr, rt2);
    }
    // fold (17, 19): hub at 21 + other hub at q ∈ {23, 25, 35, 36}
    {
      string initExpr = "(init 41 (MergedChart.E [] [] [(17, 19)]) mcl 0 0)";
      vector<int> qs = {23, 25, 35, 36};
      for (int q : qs) {
        int nc = 0;
        int rt1 = solveUniversalChartBest(41, E2, 21, {{21, 4}, {q, 5}}, 0, 16, nc);
        sNodes += nc; totalNodes += nc;
        emitConcreteTwoHub(out, "ref_17_19_21_45_" + to_string(q), 41, 21, 4, q, 5, initExpr, rt1);
        int rt2 = solveUniversalChartBest(41, E2, 21, {{21, 5}, {q, 4}}, 0, 16, nc);
        sNodes += nc; totalNodes += nc;
        emitConcreteTwoHub(out, "ref_17_19_21_54_" + to_string(q), 41, 21, 5, q, 4, initExpr, rt2);
      }
      out += "theorem ref_17_19_21_45 (q : ℕ) (hq : q ∈ [23, 25, 35, 36]) :\n"
             "    Refuted 41 [(21, 4), (q, 5)] (init 41 (MergedChart.E [] [] [(17, 19)]) mcl 0 0) := by\n"
             "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq\n"
             "  rcases hq with rfl | rfl | rfl | rfl\n"
             "  exacts [ref_17_19_21_45_23, ref_17_19_21_45_25, ref_17_19_21_45_35, ref_17_19_21_45_36]\n\n"
             "theorem ref_17_19_21_54 (q : ℕ) (hq : q ∈ [23, 25, 35, 36]) :\n"
             "    Refuted 41 [(21, 5), (q, 4)] (init 41 (MergedChart.E [] [] [(17, 19)]) mcl 0 0) := by\n"
             "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq\n"
             "  rcases hq with rfl | rfl | rfl | rfl\n"
             "  exacts [ref_17_19_21_54_23, ref_17_19_21_54_25, ref_17_19_21_54_35, ref_17_19_21_54_36]\n\n";
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_M\n";
    writeFile(outdir + "/CertsT0_M.lean", out);

    // Split the 4 hub-free (22, q) pair certificates across CertsT0_M22a (23, 25) and CertsT0_M22b (35, 36)
    auto emitM22 = [&](const string& modName, const vector<int>& qs) {
      string mo = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                  "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                  "/-!\n# Kernel-checked pair certificates for `MixedHub41` (`t = 0, b₃ = 1`, `" + modName + "`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41." + modName + "\n\n"
                  "open Completion MergedChart\n\n";
      string initExpr = "(init 41 (MergedChart.E [] [] [(17, 19)]) mcl 0 0)";
      for (int q : qs) {
        int nc = 0;
        int rt = solveUniversalChartBest(41, E2, 21, {}, bit(22) | bit(q), 16, nc);
        sNodes += nc; totalNodes += nc;
        emitTwoHubUniversal(mo, "ref_17_19_22_" + to_string(q), 41, 4, 5, initExpr,
                            "[22, " + to_string(q) + "]", 0, 0, rt);
      }
      mo += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41." + modName + "\n";
      writeFile(outdir + "/" + modName + ".lean", mo);
    };
    emitM22("CertsT0_M22a", {23, 25});
    emitM22("CertsT0_M22b", {35, 36});
    fprintf(stderr, "U-M41 step1a (t=0,b3=1): 16 certs, %lld nodes\n", sNodes);
  }

  // ==================== 1b. CertsT0_T.lean & NormalizeT0.lean ====================
  {
    long long sNodes = 0;
    vector<pair<int, int>> f111 = {{10, 12}, {14, 16}, {18, 20}};
    vector<pair<int, int>> f210 = {{10, 12}, {18, 20}, {18, 21}};
    vector<pair<int, int>> f1   = {{18, 20}};
    vector<int> stab111, stab210, stab1820;
    for (int c = 0; c < 3072; c++) {
      if (mapList(c, f111) == f111) stab111.push_back(c);
      if (mapList(c, f210) == f210) stab210.push_back(c);
      if (mapList(c, f1) == f1) stab1820.push_back(c);
    }

    // Fold-triple normalizers: 1+1+1 -> f111, 2+1+0 (no disjoint) -> f210
    map<tuple<int, int, int>, int> tblF111, tblF210;
    for (int i = 0; i < 12; i++) for (int j = i + 1; j < 12; j++) for (int k = j + 1; k < 12; k++) {
      vector<pair<int, int>> fs = {validFolds[i], validFolds[j], validFolds[k]};
      if (hasDisjointFoldsU(fs, [](int u) { return (u - 10) / 4; })) continue;
      int fc[3] = {0, 0, 0};
      for (auto [a, b] : fs) fc[(a - 10) / 4]++;
      if (fc[0] == 1 && fc[1] == 1 && fc[2] == 1) {
        int fcCode = -1;
        for (int c = 0; c < 3072 && fcCode < 0; c++) if (mapList(c, f111) == fs) fcCode = c;
        assert(fcCode >= 0);
        tblF111[{i, j, k}] = fcCode;
      } else if (fc[0] <= 2 && fc[1] <= 2 && fc[2] <= 2) {
        int fcCode = -1;
        for (int c = 0; c < 3072 && fcCode < 0; c++) if (mapList(c, f210) == fs) fcCode = c;
        assert(fcCode >= 0);
        tblF210[{i, j, k}] = fcCode;
      }
    }

    // 1h3f (1+1+1)
    vector<pair<int, int>> orbs111;
    map<pair<int, int>, pair<int, int>> tbl111;
    for (auto e : horCross) {
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(41, {}, {e}, f111, E, br)) continue;
      if (tbl111.count(e)) continue;
      int repIdx = (int)orbs111.size();
      orbs111.push_back(e);
      for (int c : stab111) {
        auto ie = mapEdge(c, e);
        if (!tbl111.count(ie)) tbl111[ie] = {c, repIdx};
      }
    }

    // 1h3f (2+1+0)
    vector<pair<int, int>> orbs210;
    map<pair<int, int>, pair<int, int>> tbl210;
    for (auto e : horNoAC) {
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(41, {}, {e}, f210, E, br)) continue;
      if (tbl210.count(e)) continue;
      int repIdx = (int)orbs210.size();
      orbs210.push_back(e);
      for (int c : stab210) {
        auto ie = mapEdge(c, e);
        if (!tbl210.count(ie)) tbl210[ie] = {c, repIdx};
      }
    }

    // 2h1f
    vector<vector<pair<int, int>>> orbs2h1f;
    map<pair<int, int>, pair<int, int>> tbl2h1f;
    auto idxNoC = [&](pair<int, int> e) -> int {
      auto it = find(horNoC.begin(), horNoC.end(), e);
      return it == horNoC.end() ? -1 : (int)(it - horNoC.begin());
    };
    for (int i = 0; i < (int)horNoC.size(); i++)
      for (int j = i + 1; j < (int)horNoC.size(); j++) {
        vector<pair<int, int>> es = {horNoC[i], horNoC[j]};
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(41, {}, es, f1, E, br)) continue;
        if (tbl2h1f.count({i, j})) continue;
        int repIdx = (int)orbs2h1f.size();
        orbs2h1f.push_back(es);
        for (int c : stab1820) {
          auto ies = mapList(c, es);
          int ii = idxNoC(ies[0]), jj = idxNoC(ies[1]);
          if (ii >= 0 && jj >= 0 && ii < jj && !tbl2h1f.count({ii, jj}))
            tbl2h1f[{ii, jj}] = {c, repIdx};
        }
      }

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked hub-independent certificates for `MixedHub41` (`t = 0, b₃ = 0`)\n\n"
                 "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_T\n\n"
                 "open Completion TreeChart MixedHub43.Defs\n\n";
    U ignAll = 0; for (int v = 22; v < 41; v++) ignAll |= bit(v);

    // Emit 1h3f (1+1+1)
    for (size_t k = 0; k < orbs111.size(); k++) {
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(41, {}, {orbs111[k]}, f111, E, br));
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 22, {}, ignAll, 8, nc);
      sNodes += nc; totalNodes += nc;
      string initExpr = "(init 41 (TreeChart.E [] [" + pairListLit({orbs111[k]}).substr(1, pairListLit({orbs111[k]}).size() - 2) +
                        "] [(10, 12), (14, 16), (18, 20)]) cl 0 0)";
      emitTwoHubUniversal(out, "ref_111_" + to_string(k), 41, 4, 5, initExpr, "(allRim 41)", 0, 0, rt);
    }
    out += "def orbits1h3f_111 : List (ℕ × ℕ) := " + pairListLit(orbs111) + "\n\n"
           "theorem refuted_1h3f_111 (e : ℕ × ℕ) (he : e ∈ orbits1h3f_111) (p q : ℕ)\n"
           "    (hp : p ∈ allRim 41) (hq : q ∈ allRim 41) :\n"
           "    Refuted 41 [(p, 4), (q, 5)] (init 41 (TreeChart.E [] [e] [(10, 12), (14, 16), (18, 20)]) cl 0 0) := by\n"
           "  simp only [orbits1h3f_111, List.mem_cons, List.not_mem_nil, or_false] at he\n"
           "  rcases he with";
    for (size_t k = 0; k < orbs111.size(); k++) out += (k ? " | rfl" : " rfl");
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbs111.size(); k++)
      out += "    ref_111_" + to_string(k) + " p q hp hq" + (k + 1 < orbs111.size() ? ",\n" : "]\n\n");

    // Emit 1h3f (2+1+0)
    for (size_t k = 0; k < orbs210.size(); k++) {
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(41, {}, {orbs210[k]}, f210, E, br));
      U ign3 = 0; for (int v = 22; v < 41; v++) if (br[v] == 3) ign3 |= bit(v);
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 22, {}, ign3, 8, nc);
      sNodes += nc; totalNodes += nc;
      string eLit = pairListLit({orbs210[k]});
      string initExpr = "(init 41 (TreeChart.E [] " + eLit + " [(10, 12), (18, 20), (18, 21)]) cl 0 0)";
      string hubSet = "(branchRim 41 [] " + eLit + " [(10, 12), (18, 20), (18, 21)] 3)";
      emitTwoHubUniversal(out, "ref_210_" + to_string(k), 41, 4, 5, initExpr, hubSet, 0, 0, rt);
    }
    out += "def orbits1h3f_210 : List (ℕ × ℕ) := " + pairListLit(orbs210) + "\n\n"
           "theorem refuted_1h3f_210 (e : ℕ × ℕ) (he : e ∈ orbits1h3f_210) (p q : ℕ)\n"
           "    (hp : p ∈ branchRim 41 [] [e] [(10, 12), (18, 20), (18, 21)] 3)\n"
           "    (hq : q ∈ branchRim 41 [] [e] [(10, 12), (18, 20), (18, 21)] 3) :\n"
           "    Refuted 41 [(p, 4), (q, 5)] (init 41 (TreeChart.E [] [e] [(10, 12), (18, 20), (18, 21)]) cl 0 0) := by\n"
           "  simp only [orbits1h3f_210, List.mem_cons, List.not_mem_nil, or_false] at he\n"
           "  rcases he with";
    for (size_t k = 0; k < orbs210.size(); k++) out += (k ? " | rfl" : " rfl");
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbs210.size(); k++)
      out += "    ref_210_" + to_string(k) + " p q hp hq" + (k + 1 < orbs210.size() ? ",\n" : "]\n\n");

    // Emit 2h1f chunked
    struct H2Item { vector<pair<int, int>> hor; string cs; int nc; };
    vector<H2Item> h2Items;
    for (auto& es : orbs2h1f) {
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(41, {}, es, f1, E, br));
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 22, {}, ignAll, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      h2Items.push_back({es, cs, nc});
    }
    out += "noncomputable def check2h1fEntry (entry : List (ℕ × ℕ) × Cert) : Bool :=\n"
           "  let st := init 41 (TreeChart.E [] entry.1 [(18, 20)]) cl 0 0\n"
           "  check 41 [] [] entry.2 st.1 st.2.1 st.2.2 &&\n"
           "  (allRim 41).all fun p => !mentions entry.2 p\n\n";
    int nChunks = 0; size_t pos = 0;
    while (pos < h2Items.size()) {
      int acc = 0; size_t start = pos;
      while (pos < h2Items.size() && (pos == start || (acc + h2Items[pos].nc <= 3500 && pos - start < 40))) {
        acc += h2Items[pos].nc; pos++;
      }
      string cn = "h2Chunk" + to_string(nChunks);
      out += "noncomputable def " + cn + " : List (List (ℕ × ℕ) × Cert) := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  (" + pairListLit(h2Items[i].hor) + ",\n   " + h2Items[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "def " + cn + "Orbits : List (List (ℕ × ℕ)) := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  " + pairListLit(h2Items[i].hor) + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
      out += "theorem " + cn + "_ok : " + cn + ".all check2h1fEntry = true := by decide +kernel\n\n";
      nChunks++;
    }
    out += "def orbits2h1f : List (List (ℕ × ℕ)) :=\n  ";
    for (int k = 0; k < nChunks; k++) out += (k ? " ++ " : "") + string("h2Chunk") + to_string(k) + "Orbits";
    out += "\n\n";
    out += "private theorem refuted_2h1f_of_chunk {xs : List (List (ℕ × ℕ) × Cert)}\n"
           "    (hok : xs.all check2h1fEntry = true) {hor : List (ℕ × ℕ)} (hs : hor ∈ xs.map Prod.fst)\n"
           "    (p q : ℕ) (hp : p ∈ allRim 41) (hq : q ∈ allRim 41) :\n"
           "    Refuted 41 [(p, 4), (q, 5)] (init 41 (TreeChart.E [] hor [(18, 20)]) cl 0 0) := by\n"
           "  obtain ⟨⟨hor', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
           "  have he := List.all_eq_true.mp hok _ hmem\n"
           "  dsimp only [check2h1fEntry, init] at he\n"
           "  simp only [Bool.and_eq_true] at he\n"
           "  have hnp : mentions c p = false := by simpa using List.all_eq_true.mp he.2 p hp\n"
           "  have hnq : mentions c q = false := by simpa using List.all_eq_true.mp he.2 q hq\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ (check_two_of_nil _ _ _ hnp hnq he.1)\n\n"
           "theorem refuted_2h1f (hor : List (ℕ × ℕ)) (hmem : hor ∈ orbits2h1f)\n"
           "    (p q : ℕ) (hp : p ∈ allRim 41) (hq : q ∈ allRim 41) :\n"
           "    Refuted 41 [(p, 4), (q, 5)] (init 41 (TreeChart.E [] hor [(18, 20)]) cl 0 0) := by\n"
           "  simp only [orbits2h1f, List.mem_append] at hmem\n";
    string pat = "h0";
    for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    out += "  rcases hmem with " + pat + "\n";
    for (int k = 0; k < nChunks; k++)
      out += "  · rw [h2Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
             "; exact refuted_2h1f_of_chunk h2Chunk" + to_string(k) + "_ok h" + to_string(k) + " p q hp hq\n";
    out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_T\n";
    writeFile(outdir + "/CertsT0_T.lean", out);
    fprintf(stderr, "U-M41 step1b (t=0,b3=0): %zu 111 + %zu 210 + %zu 2h1f, %lld nodes\n",
            orbs111.size(), orbs210.size(), orbs2h1f.size(), sNodes);

    // NormalizeT0.lean
    string nout = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT0_T\n\n"
                  "/-!\n# Precomputed orbit normalization tables for `MixedHub41` (`t = 0`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT0\n\n"
                  "open RootedTree TreeChart MergedChart MixedHub43.Defs MixedHub41.Defs CertsT0_T\n\n";
    // mfold normalizer for Step 1a
    nout += "def lookupT0_mfold (u v : ℕ) : ℕ × (ℕ × ℕ) :=\n  match u * 32 + v with\n";
    for (auto fd : validMFolds) {
      int fc = -1; pair<int, int> rep{11, 12};
      for (auto r : vector<pair<int, int>>{{11, 12}, {17, 19}})
        for (int c = 0; c < 64 && fc < 0; c++) if (mMapEdge(c, r) == fd) { fc = c; rep = r; }
      assert(fc >= 0);
      nout += "  | " + to_string(fd.first * 32 + fd.second) + " => (" + to_string(fc) + ", (" +
              to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    nout += "  | _ => (0, (11, 12))\n\n"
            "theorem lookupT0_mfold_ok : ∀ f ∈ validMFolds,\n"
            "    let r := lookupT0_mfold f.1 f.2\n"
            "    (r.2 = (11, 12) ∨ r.2 = (17, 19)) ∧ normEdge (mAut r.1) r.2 = f := by decide +kernel\n\n";
    // f111 fold-triple normalizer
    {
      map<int, string> mt;
      for (auto& [key, c] : tblF111) {
        auto [i, j, k] = key;
        mt[i * 144 + j * 12 + k] = to_string(c);
      }
      nout += "def lookupT0_f111 (i j k : ℕ) : ℕ :=\n";
      emitTwoLevelMatch(nout, "i * 144 + j * 12 + k", mt, "0", 144);
      nout += "theorem lookupT0_f111_ok : ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, ∀ k ∈ List.range 12,\n"
              "    i < j → j < k →\n"
              "    let fs := [validFolds.getD i (10, 12), validFolds.getD j (10, 12), validFolds.getD k (10, 12)]\n"
              "    foldCountTree fs 1 = 1 → foldCountTree fs 2 = 1 → foldCountTree fs 3 = 1 →\n"
              "    mapsEdgeSet (fullAut (lookupT0_f111 i j k)) [(10, 12), (14, 16), (18, 20)] fs = true := by decide +kernel\n\n";
    }
    // f210 fold-triple normalizer
    {
      map<int, string> mt;
      for (auto& [key, c] : tblF210) {
        auto [i, j, k] = key;
        mt[i * 144 + j * 12 + k] = to_string(c);
      }
      nout += "def lookupT0_f210 (i j k : ℕ) : ℕ :=\n";
      emitTwoLevelMatch(nout, "i * 144 + j * 12 + k", mt, "0", 144);
      nout += "theorem lookupT0_f210_ok : ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, ∀ k ∈ List.range 12,\n"
              "    i < j → j < k →\n"
              "    let fs := [validFolds.getD i (10, 12), validFolds.getD j (10, 12), validFolds.getD k (10, 12)]\n"
              "    hasDisjointFoldsTree fs = false →\n"
              "    foldCountTree fs 1 ≤ 2 → foldCountTree fs 2 ≤ 2 → foldCountTree fs 3 ≤ 2 →\n"
              "    ¬(foldCountTree fs 1 = 1 ∧ foldCountTree fs 2 = 1 ∧ foldCountTree fs 3 = 1) →\n"
              "    mapsEdgeSet (fullAut (lookupT0_f210 i j k)) [(10, 12), (18, 20), (18, 21)] fs = true := by decide +kernel\n\n";
    }
    // 1h3f 111 edge lookup
    nout += "def lookupT0_111 (a b : ℕ) : ℕ × (ℕ × ℕ) :=\n  match a * 32 + b with\n";
    for (auto& [e, cr] : tbl111) {
      auto rep = orbs111[cr.second];
      nout += "  | " + to_string(e.first * 32 + e.second) + " => (" + to_string(cr.first) + ", (" +
              to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    nout += "  | _ => (0, (10, 14))\n\n"
            "theorem lookupT0_111_ok : ∀ e ∈ allHorCross,\n"
            "    isFeas [] [e] [(10, 12), (14, 16), (18, 20)] = true →\n"
            "    let r := lookupT0_111 e.1 e.2\n"
            "    r.2 ∈ orbits1h3f_111 ∧\n"
            "    mapsEdgeSet (fullAut r.1) [(10, 12), (14, 16), (18, 20)] [(10, 12), (14, 16), (18, 20)] = true ∧\n"
            "    normEdge (fullAut r.1) r.2 = e := by decide +kernel\n\n";
    // 1h3f 210 edge lookup
    nout += "def lookupT0_210 (a b : ℕ) : ℕ × (ℕ × ℕ) :=\n  match a * 32 + b with\n";
    for (auto& [e, cr] : tbl210) {
      auto rep = orbs210[cr.second];
      nout += "  | " + to_string(e.first * 32 + e.second) + " => (" + to_string(cr.first) + ", (" +
              to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    nout += "  | _ => (0, (10, 14))\n\n"
            "theorem lookupT0_210_ok : ∀ e ∈ allHorNoAC,\n"
            "    isFeas [] [e] [(10, 12), (18, 20), (18, 21)] = true →\n"
            "    let r := lookupT0_210 e.1 e.2\n"
            "    r.2 ∈ orbits1h3f_210 ∧\n"
            "    mapsEdgeSet (fullAut r.1) [(10, 12), (18, 20), (18, 21)] [(10, 12), (18, 20), (18, 21)] = true ∧\n"
            "    normEdge (fullAut r.1) r.2 = e := by decide +kernel\n\n";
    // 2h1f pair lookup
    {
      map<int, string> mt;
      for (auto& [key, cr] : tbl2h1f) {
        auto [i, j] = key;
        mt[i * 64 + j] = "(" + to_string(cr.first) + ", " + pairListLit(orbs2h1f[cr.second]) + ")";
      }
      nout += "noncomputable def lookupT0_2h1f (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n";
      emitTwoLevelMatch(nout, "i * 64 + j", mt, "(0, [])", 64);
    }
    for (int s = 0; s < 4; s++) {
      int lo = s * 15, hi = min((int)horNoC.size(), (s + 1) * 15);
      nout += "private theorem lookupT0_2h1f_ok_" + to_string(s) + " : ∀ i ∈ (List.range " + to_string(hi - lo) +
              ").map (· + " + to_string(lo) + "), ∀ j ∈ List.range " + to_string(horNoC.size()) + ", i < j →\n"
              "    let e₁ := allHorNoC.getD i (10, 11); let e₂ := allHorNoC.getD j (10, 11)\n"
              "    isFeas [] [e₁, e₂] [(18, 20)] = true →\n"
              "    let r := lookupT0_2h1f i j\n"
              "    r.2 ∈ orbits2h1f ∧ normEdge (fullAut r.1) (18, 20) = (18, 20) ∧\n"
              "    mapsEdgeSet (fullAut r.1) r.2 [e₁, e₂] = true := by decide +kernel\n\n";
    }
    nout += "theorem lookupT0_2h1f_ok (i j : ℕ) (hi : i < 60) (hj : j < 60) (hij : i < j)\n"
            "    (hf : isFeas [] [allHorNoC.getD i (10, 11), allHorNoC.getD j (10, 11)] [(18, 20)] = true) :\n"
            "    let r := lookupT0_2h1f i j\n"
            "    r.2 ∈ orbits2h1f ∧ normEdge (fullAut r.1) (18, 20) = (18, 20) ∧\n"
            "    mapsEdgeSet (fullAut r.1) r.2 [allHorNoC.getD i (10, 11), allHorNoC.getD j (10, 11)] = true := by\n"
            "  have hj' : j ∈ List.range 60 := List.mem_range.mpr hj\n"
            "  by_cases h0 : i < 15\n"
            "  · exact lookupT0_2h1f_ok_0 i (List.mem_map.mpr ⟨i, List.mem_range.mpr h0, by omega⟩) j hj' hij hf\n"
            "  · by_cases h1 : i < 30\n"
            "    · exact lookupT0_2h1f_ok_1 i (List.mem_map.mpr ⟨i - 15, List.mem_range.mpr (by omega), by omega⟩) j hj' hij hf\n"
            "    · by_cases h2 : i < 45\n"
            "      · exact lookupT0_2h1f_ok_2 i (List.mem_map.mpr ⟨i - 30, List.mem_range.mpr (by omega), by omega⟩) j hj' hij hf\n"
            "      · exact lookupT0_2h1f_ok_3 i (List.mem_map.mpr ⟨i - 45, List.mem_range.mpr (by omega), by omega⟩) j hj' hij hf\n\n"
            "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT0\n";
    writeFile(outdir + "/NormalizeT0.lean", nout);
  }

  // ==================== 3. CertsA2.lean & NormalizeA2.lean ====================
  {
    long long sNodes = 0;
    struct A2Orb { bool mode; int h4, h5; vector<pair<int, int>> hor, folds; };
    vector<A2Orb> orbsA2T3;
    map<tuple<int, int, int, int, int>, pair<int, int>> tblA2_1h;
    map<tuple<int, int, int, int, int>, pair<int, int>> tblA2_2f;

    vector<pair<int, int>> l2Hor, l2Folds[2];
    for (int i = 10; i < 20; i++) for (int j = i + 1; j < 20; j++) l2Hor.push_back({i, j});
    for (int mode = 0; mode < 2; mode++) {
      int p0[10] = {4, 5, 6, 6, 7, 7, 8, 8, 9, 9};
      int p1[10] = {4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
      int* p = mode ? p1 : p0;
      for (int i = 0; i < 10; i++) for (int j = i + 1; j < 10; j++)
        if ((p[i] - 4) / 2 == (p[j] - 4) / 2 && p[i] != p[j])
          l2Folds[mode].push_back({10 + i, 10 + j});
    }
    auto l2BaseMaskC = [](bool mode, int u) -> int {
      int p0[10] = {4, 5, 6, 6, 7, 7, 8, 8, 9, 9};
      int p1[10] = {4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
      int br = 1 + ((mode ? p1[u - 10] : p0[u - 10]) - 4) / 2;
      int c = 1 << (br - 1);
      if (mode && u == 13) c |= 1;
      if (mode && u == 10) c |= 2;
      return c;
    };
    auto l2AncC = [](bool mode, int u) -> int {
      int p0[10] = {4, 5, 6, 6, 7, 7, 8, 8, 9, 9};
      int p1[10] = {4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
      return 1 + ((mode ? p1[u - 10] : p0[u - 10]) - 4) / 2;
    };
    auto l2MapEdge = [&](bool mode, int c, pair<int, int> e) {
      return mkP(l2AutC(mode, c, e.first), l2AutC(mode, c, e.second));
    };
    auto l2MapList = [&](bool mode, int c, const vector<pair<int, int>>& es) {
      vector<pair<int, int>> r;
      for (auto e : es) r.push_back(l2MapEdge(mode, c, e));
      sort(r.begin(), r.end());
      return r;
    };

    // t=2 (mode=true, h5=10, 0h1f): fold orbits under stab of 10 in l2Aut true
    vector<pair<int, int>> orbsA2T2;
    map<pair<int, int>, pair<int, int>> tblA2T2;
    for (auto fd : l2Folds[1]) {
      if (tblA2T2.count(fd)) continue;
      int repIdx = (int)orbsA2T2.size();
      orbsA2T2.push_back(fd);
      for (int c = 0; c < 64; c++) if (l2AutC(true, c, 10) == 10) {
        auto ifd = l2MapEdge(true, c, fd);
        if (!tblA2T2.count(ifd)) tblA2T2[ifd] = {c, repIdx};
      }
    }

    // t=3 (both modes, 1h0f and 0h2f)
    for (int mode = 0; mode < 2; mode++) {
      int nAut = mode ? 64 : 256;
      for (int h4 = 10; h4 < 20; h4++) for (int h5 = 10; h5 < 20; h5++) if (h4 != h5) {
        int baseCov = l2BaseMaskC(mode, h4) | l2BaseMaskC(mode, h5);
        for (auto e : l2Hor) {
          int cov = baseCov;
          if (e.first == h4 || e.first == h5) cov |= (1 << (l2AncC(mode, e.second) - 1));
          if (e.second == h4 || e.second == h5) cov |= (1 << (l2AncC(mode, e.first) - 1));
          if (cov != 7) continue;
          vector<pair<int, int>> E; vector<int> br;
          if (!buildL2Chart(mode, {{h4, 1}, {h5, 2}}, {e}, {}, E, br)) continue;
          auto key = make_tuple(mode, h4, h5, e.first, e.second);
          if (tblA2_1h.count(key)) continue;
          int repIdx = (int)orbsA2T3.size();
          orbsA2T3.push_back({(bool)mode, h4, h5, {e}, {}});
          for (int c = 0; c < nAut; c++) {
            int ih4 = l2AutC(mode, c, h4), ih5 = l2AutC(mode, c, h5);
            auto ie = l2MapEdge(mode, c, e);
            auto ik = make_tuple(mode, ih4, ih5, ie.first, ie.second);
            if (!tblA2_1h.count(ik)) tblA2_1h[ik] = {c, repIdx};
          }
        }
        if (baseCov == 7) {
          int nf = (int)l2Folds[mode].size();
          for (int i = 0; i < nf; i++) for (int j = i + 1; j < nf; j++) {
            vector<pair<int, int>> fs = {l2Folds[mode][i], l2Folds[mode][j]};
            vector<pair<int, int>> E; vector<int> br;
            if (!buildL2Chart(mode, {{h4, 1}, {h5, 2}}, {}, fs, E, br)) continue;
            auto key = make_tuple(mode, h4, h5, i, j);
            if (tblA2_2f.count(key)) continue;
            int repIdx = (int)orbsA2T3.size();
            orbsA2T3.push_back({(bool)mode, h4, h5, {}, fs});
            for (int c = 0; c < nAut; c++) {
              int ih4 = l2AutC(mode, c, h4), ih5 = l2AutC(mode, c, h5);
              auto ifs = l2MapList(mode, c, fs);
              int ii = (int)(find(l2Folds[mode].begin(), l2Folds[mode].end(), ifs[0]) - l2Folds[mode].begin());
              int jj = (int)(find(l2Folds[mode].begin(), l2Folds[mode].end(), ifs[1]) - l2Folds[mode].begin());
              if (ii < jj && jj < nf) {
                auto ik = make_tuple(mode, ih4, ih5, ii, jj);
                if (!tblA2_2f.count(ik)) tblA2_2f[ik] = {c, repIdx};
              }
            }
          }
        }
      }
    }

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for `MixedHub41` (`a₂ = 1`)\n\n"
                 "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsA2\n\n"
                 "open Completion L2Chart\n\n";
    // Mode 1, t=1: h4=10, k ∈ [33, 34]
    {
      vector<pair<int, int>> E; vector<int> br;
      assert(buildL2Chart(true, {{10, 1}}, {}, {}, E, br));
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 20, {{10, 4}}, bit(33) | bit(34), 16, nc);
      sNodes += nc; totalNodes += nc;
      string initExpr = "(init 41 (L2Chart.E true [(10, 1)] [] []) l2cl 0 0)";
      emitAddSecond(out, "ref_a2_t1", 41, 10, 4, 5, initExpr, "[33, 34]", rt);
    }
    // Mode 1, t=2: h5=10, 3 fold orbits, h4 ∈ L2Chart.branchRim true 41 [(10, 2)] [] [fd] 3
    for (size_t k = 0; k < orbsA2T2.size(); k++) {
      auto fd = orbsA2T2[k];
      vector<pair<int, int>> E; vector<int> br;
      assert(buildL2Chart(true, {{10, 2}}, {}, {fd}, E, br));
      U ign = 0; for (int v = 20; v < 41; v++) if (br[v] == 3) ign |= bit(v);
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 20, {{10, 5}}, ign, 16, nc);
      sNodes += nc; totalNodes += nc;
      string fLit = pairListLit({fd});
      string initExpr = "(init 41 (L2Chart.E true [(10, 2)] [] " + fLit + ") l2cl 0 0)";
      string hubSet = "(L2Chart.branchRim true 41 [(10, 2)] [] " + fLit + " 3)";
      emitAddSecond(out, "ref_a2_t2_" + to_string(k), 41, 10, 5, 4, initExpr, hubSet, rt);
    }
    out += "def orbitsA2T2 : List (ℕ × ℕ) := " + pairListLit(orbsA2T2) + "\n\n"
           "theorem refuted_a2_t2 (fd : ℕ × ℕ) (hfd : fd ∈ orbitsA2T2)\n"
           "    (p : ℕ) (hp : p ∈ L2Chart.branchRim true 41 [(10, 2)] [] [fd] 3) :\n"
           "    Refuted 41 [(10, 5), (p, 4)] (init 41 (L2Chart.E true [(10, 2)] [] [fd]) l2cl 0 0) := by\n"
           "  simp only [orbitsA2T2, List.mem_cons, List.not_mem_nil, or_false] at hfd\n"
           "  rcases hfd with";
    for (size_t k = 0; k < orbsA2T2.size(); k++) out += (k ? " | rfl" : " rfl");
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbsA2T2.size(); k++)
      out += "    ref_a2_t2_" + to_string(k) + " p hp" + (k + 1 < orbsA2T2.size() ? ",\n" : "]\n\n");

    // t=3 chunked
    auto a2SpecLit = [](const A2Orb& o) {
      return "(" + string(o.mode ? "true" : "false") + ", " + to_string(o.h4) + ", " + to_string(o.h5) +
             ", " + pairListLit(o.hor) + ", " + pairListLit(o.folds) + ")";
    };
    struct A2Item { A2Orb orb; string cs; int nc; };
    vector<A2Item> items;
    for (auto& o : orbsA2T3) {
      vector<pair<int, int>> E; vector<int> br;
      assert(buildL2Chart(o.mode, {{o.h4, 1}, {o.h5, 2}}, o.hor, o.folds, E, br));
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 20, {{o.h4, 4}, {o.h5, 5}}, 0, 16, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      items.push_back({o, cs, nc});
    }
    out += "abbrev A2Spec := Bool × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
           "noncomputable def checkA2Entry (entry : A2Spec × Cert) : Bool :=\n"
           "  let (m, h4, h5, hor, folds) := entry.1\n"
           "  let st := init 41 (L2Chart.E m [(h4, 1), (h5, 2)] hor folds) l2cl 0 0\n"
           "  check 41 [] [(h4, 4), (h5, 5)] entry.2 st.1 st.2.1 st.2.2\n\n";
    int nChunks = 0; size_t pos = 0;
    while (pos < items.size()) {
      int acc = 0; size_t start = pos;
      while (pos < items.size() && (pos == start || (acc + items[pos].nc <= 3500 && pos - start < 40))) {
        acc += items[pos].nc; pos++;
      }
      string cn = "a2Chunk" + to_string(nChunks);
      out += "noncomputable def " + cn + " : List (A2Spec × Cert) := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  (" + a2SpecLit(items[i].orb) + ",\n   " + items[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "def " + cn + "Orbits : List A2Spec := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  " + a2SpecLit(items[i].orb) + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
      out += "theorem " + cn + "_ok : " + cn + ".all checkA2Entry = true := by decide +kernel\n\n";
      nChunks++;
    }
    out += "def orbitsA2T3 : List A2Spec :=\n  ";
    for (int k = 0; k < nChunks; k++) out += (k ? " ++ " : "") + string("a2Chunk") + to_string(k) + "Orbits";
    out += "\n\n";
    out += "private theorem refuted_of_chunk {xs : List (A2Spec × Cert)}\n"
           "    (hok : xs.all checkA2Entry = true) {s : A2Spec} (hs : s ∈ xs.map Prod.fst) :\n"
           "    Refuted 41 [(s.2.1, 4), (s.2.2.1, 5)]\n"
           "      (init 41 (L2Chart.E s.1 [(s.2.1, 1), (s.2.2.1, 2)] s.2.2.2.1 s.2.2.2.2) l2cl 0 0) := by\n"
           "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
           "  have he := List.all_eq_true.mp hok _ hmem\n"
           "  dsimp only [checkA2Entry, init] at he\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n"
           "theorem refuted_a2_t3 (s : A2Spec) (hs : s ∈ orbitsA2T3) :\n"
           "    Refuted 41 [(s.2.1, 4), (s.2.2.1, 5)]\n"
           "      (init 41 (L2Chart.E s.1 [(s.2.1, 1), (s.2.2.1, 2)] s.2.2.2.1 s.2.2.2.2) l2cl 0 0) := by\n"
           "  simp only [orbitsA2T3, List.mem_append] at hs\n";
    string pat = "h0";
    for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    out += "  rcases hs with " + pat + "\n";
    for (int k = 0; k < nChunks; k++)
      out += "  · rw [a2Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
             "; exact refuted_of_chunk a2Chunk" + to_string(k) + "_ok h" + to_string(k) + "\n";
    out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsA2\n";
    writeFile(outdir + "/CertsA2.lean", out);
    fprintf(stderr, "U-M41 step3 (a2=1): 1 t1 + %zu t2 + %zu t3 (%d chunks), %lld nodes\n",
            orbsA2T2.size(), orbsA2T3.size(), nChunks, sNodes);

    // NormalizeA2.lean
    string nout = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsA2\n\n"
                  "/-!\n# Precomputed orbit normalization tables for `MixedHub41` (`a₂ = 1`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeA2\n\n"
                  "open L2Chart MixedHub43.Defs MixedHub41.Defs CertsA2\n\n";
    nout += "def lookupA2_t2 (u v : ℕ) : ℕ × (ℕ × ℕ) :=\n  match u * 32 + v with\n";
    for (auto& [fd, cr] : tblA2T2) {
      auto rep = orbsA2T2[cr.second];
      nout += "  | " + to_string(fd.first * 32 + fd.second) + " => (" + to_string(cr.first) + ", (" +
              to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
    }
    nout += "  | _ => (0, (10, 11))\n\n"
            "theorem lookupA2_t2_ok : ∀ f ∈ l2ValidFolds true,\n"
            "    let r := lookupA2_t2 f.1 f.2\n"
            "    l2Aut true r.1 10 = 10 ∧ r.2 ∈ orbitsA2T2 ∧ normEdge (l2Aut true r.1) r.2 = f := by decide +kernel\n\n";
    // t=3 1h lookup
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblA2_1h) {
        auto [m, h4, h5, a, b] = key;
        int pk = (((m * 16 + (h4 - 10)) * 16 + (h5 - 10)) * 16 + (a - 10)) * 16 + (b - 10);
        mt[pk] = "(" + to_string(cr.first) + ", " + a2SpecLit(orbsA2T3[cr.second]) + ")";
      }
      nout += "noncomputable def lookupA2_1h (m : Bool) (h4 h5 a b : ℕ) : ℕ × A2Spec :=\n";
      emitTwoLevelMatch(nout, "((((if m then 1 else 0) * 16 + (h4 - 10)) * 16 + (h5 - 10)) * 16 + (a - 10)) * 16 + (b - 10)",
                        mt, "(0, (false, 10, 11, [], []))", 256);
      for (int m = 0; m < 2; m++) {
        string ms = m ? "true" : "false";
        nout += "theorem lookupA2_1h_ok_" + ms + " : ∀ h4 ∈ l2parents, ∀ h5 ∈ l2parents, h4 ≠ h5 →\n"
                "    ∀ e ∈ l2AllHor, l2BranchCov " + ms + " h4 h5 [e] = 7 →\n"
                "    l2IsFeas [(h4, 1), (h5, 2)] [e] [] = true →\n"
                "    let r := lookupA2_1h " + ms + " h4 h5 e.1 e.2\n"
                "    r.2.1 = " + ms + " ∧ r.2 ∈ orbitsA2T3 ∧\n"
                "    l2Aut " + ms + " r.1 r.2.2.1 = h4 ∧ l2Aut " + ms + " r.1 r.2.2.2.1 = h5 ∧\n"
                "    mapsEdgeSet (l2Aut " + ms + " r.1) r.2.2.2.2.1 [e] = true ∧ r.2.2.2.2.2 = [] := by decide +kernel\n\n";
      }
    }
    // t=3 2f lookup
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblA2_2f) {
        auto [m, h4, h5, i, j] = key;
        int pk = (((m * 16 + (h4 - 10)) * 16 + (h5 - 10)) * 16 + i) * 16 + j;
        mt[pk] = "(" + to_string(cr.first) + ", " + a2SpecLit(orbsA2T3[cr.second]) + ")";
      }
      nout += "noncomputable def lookupA2_2f (m : Bool) (h4 h5 i j : ℕ) : ℕ × A2Spec :=\n";
      emitTwoLevelMatch(nout, "((((if m then 1 else 0) * 16 + (h4 - 10)) * 16 + (h5 - 10)) * 16 + i) * 16 + j",
                        mt, "(0, (false, 10, 11, [], []))", 256);
      for (int m = 0; m < 2; m++) {
        string ms = m ? "true" : "false";
        int nf = (int)l2Folds[m].size();
        nout += "theorem lookupA2_2f_ok_" + ms + " : ∀ h4 ∈ l2parents, ∀ h5 ∈ l2parents, h4 ≠ h5 →\n"
                "    l2BranchCov " + ms + " h4 h5 [] = 7 →\n"
                "    ∀ i ∈ List.range " + to_string(nf) + ", ∀ j ∈ List.range " + to_string(nf) + ", i < j →\n"
                "    let fs := [(l2ValidFolds " + ms + ").getD i (10, 11), (l2ValidFolds " + ms + ").getD j (10, 11)]\n"
                "    l2IsFeas [(h4, 1), (h5, 2)] [] fs = true →\n"
                "    let r := lookupA2_2f " + ms + " h4 h5 i j\n"
                "    r.2.1 = " + ms + " ∧ r.2 ∈ orbitsA2T3 ∧\n"
                "    l2Aut " + ms + " r.1 r.2.2.1 = h4 ∧ l2Aut " + ms + " r.1 r.2.2.2.1 = h5 ∧\n"
                "    r.2.2.2.2.1 = [] ∧ mapsEdgeSet (l2Aut " + ms + " r.1) r.2.2.2.2.2 fs = true := by decide +kernel\n\n";
      }
    }
    nout += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeA2\n";
    writeFile(outdir + "/NormalizeA2.lean", nout);
  }

  // ==================== 4a. CertsB3T2_Cut.lean, CertsB3T2.lean & NormalizeB3T2.lean ====================
  {
    long long sNodes = 0;
    struct B3T2Orb { int lk; vector<pair<int, int>> hor, folds; };
    struct B3T2Sub { int lk; vector<pair<int, int>> hor, folds; int cls; };
    vector<B3T2Orb> orbsB3T2;
    map<tuple<int, int, int, int, int>, pair<int, int>> tbl1h1f;
    map<tuple<int, int, int, int>, pair<int, int>> tbl0h3f;

    auto mB3T2ValidC = [&](int lk, const vector<pair<int, int>>& hor, const vector<pair<int, int>>& folds) -> bool {
      int kmask = mLabelMask(lk), wmask = 7 ^ kmask;
      if (hasDisjointFoldsU(folds, [&](int u) { return mBr[u - 10]; })) return false;
      for (auto [a, b] : hor) if ((mLabelMask(a) & mLabelMask(b) & wmask) != 0) return false;
      int fc[3] = {0, 0, 0};
      for (auto [a, b] : folds) {
        int bi = mBr[a - 10]; fc[bi]++;
        if ((wmask & (1 << bi)) && bi < 2) return false;
        if ((wmask & (1 << bi)) && fc[bi] > 1) return false;
        if (fc[bi] > 2) return false;
      }
      int covK = kmask;
      for (auto [a, b] : hor) { if (a == lk) covK |= mLabelMask(b); if (b == lk) covK |= mLabelMask(a); }
      int miss = 7 ^ covK;
      if (miss != 0 && miss != 1 && miss != 2 && miss != 3 && miss != 4) return false;
      vector<pair<int, int>> E;
      return buildMergedChart(41, {{lk, 2}}, hor, folds, E);
    };

    for (int lk : {10, 11, 12, 17}) {
      vector<int> stab;
      for (int c = 0; c < 64; c++) if (mcAut(c, lk) == lk) stab.push_back(c);
      // 1h1f
      for (auto e : mAllHor) for (auto fd : validMFolds) {
        if (!mB3T2ValidC(lk, {e}, {fd})) continue;
        auto key = make_tuple(lk, e.first, e.second, fd.first, fd.second);
        if (tbl1h1f.count(key)) continue;
        int repIdx = (int)orbsB3T2.size();
        orbsB3T2.push_back({lk, {e}, {fd}});
        for (int c : stab) {
          auto ie = mMapEdge(c, e);
          auto ifd = mMapEdge(c, fd);
          auto ik = make_tuple(lk, ie.first, ie.second, ifd.first, ifd.second);
          if (!tbl1h1f.count(ik)) tbl1h1f[ik] = {c, repIdx};
        }
      }
      // 0h3f
      for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) for (int k = j + 1; k < 8; k++) {
        vector<pair<int, int>> fs = {validMFolds[i], validMFolds[j], validMFolds[k]};
        if (!mB3T2ValidC(lk, {}, fs)) continue;
        auto key = make_tuple(lk, i, j, k);
        if (tbl0h3f.count(key)) continue;
        int repIdx = (int)orbsB3T2.size();
        orbsB3T2.push_back({lk, {}, fs});
        for (int c : stab) {
          auto ifs = mMapList(c, fs);
          int ii = (int)(find(validMFolds.begin(), validMFolds.end(), ifs[0]) - validMFolds.begin());
          int jj = (int)(find(validMFolds.begin(), validMFolds.end(), ifs[1]) - validMFolds.begin());
          int kk = (int)(find(validMFolds.begin(), validMFolds.end(), ifs[2]) - validMFolds.begin());
          if (ii < jj && jj < kk && kk < 8) {
            auto ik = make_tuple(lk, ii, jj, kk);
            if (!tbl0h3f.count(ik)) tbl0h3f[ik] = {c, repIdx};
          }
        }
      }
    }

    auto b3t2OrbLit = [](const B3T2Orb& o) {
      return "(" + to_string(o.lk) + ", " + pairListLit(o.hor) + ", " + pairListLit(o.folds) + ")";
    };
    auto b3t2SubLit = [](const B3T2Sub& s) {
      return "(" + to_string(s.lk) + ", " + pairListLit(s.hor) + ", " + pairListLit(s.folds) + ", " + to_string(s.cls) + ")";
    };

    string cutOut = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                    "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                    "/-!\n# Cut-piece certificates for `MixedHub41` (`b₃ = 1, t = 2`)\n\n"
                    "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                    "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T2_Cut\n\n"
                    "open Completion MergedChart MixedHub41.Defs\n\n"
                    "abbrev B3T2Spec := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ\n\n"
                    "def b3T2HubSet (s : B3T2Spec) : List ℕ :=\n"
                    "  let (lk, hor, folds, cls) := s\n"
                    "  if cls == 0 then mRimByMask 41 [(lk, 2)] hor folds (7 ^^^ mKBranchCov lk hor)\n"
                    "  else mRimByClass 41 [(lk, 2)] hor folds cls\n\n";

    struct SubItem { B3T2Sub sub; string cs; int nc; };
    vector<SubItem> uncutSubs;
    vector<pair<B3T2Sub, string>> cutSubs;

    for (auto& o : orbsB3T2) {
      vector<pair<int, int>> E; vector<int> rimBr;
      assert(buildMergedChart(41, {{o.lk, 2}}, o.hor, o.folds, E));
      assert(mBranchOfRim({{o.lk, 2}}, o.hor, o.folds, rimBr));
      int covK = mLabelMask(o.lk);
      for (auto [a, b] : o.hor) { if (a == o.lk) covK |= mLabelMask(b); if (b == o.lk) covK |= mLabelMask(a); }
      int miss = 7 ^ covK;
      vector<pair<int, U>> clsMasks;
      if (miss != 0) {
        U ign = 0; for (int v = 21; v < 41; v++) if ((rimBr[v] & miss) == miss) ign |= bit(v);
        if (ign) clsMasks.push_back({0, ign});
      } else {
        for (int cls : {1, 2, 3, 4}) {
          U ign = 0; for (int v = 21; v < 41; v++) if (rimBr[v] == cls) ign |= bit(v);
          if (ign) clsMasks.push_back({cls, ign});
        }
      }
      for (auto [cls, ign] : clsMasks) {
        int nc = 0;
        int rt = solveUniversalChartBest(41, E, 21, {{o.lk, 5}}, ign, 32, nc);
        sNodes += nc; totalNodes += nc;
        B3T2Sub sub{o.lk, o.hor, o.folds, cls};
        if (!pieces.empty()) {
          string tag = "ref_cut_" + to_string(cutSubs.size());
          string initExpr = "(init 41 (MergedChart.E [(" + to_string(o.lk) + ", 2)] " +
                            pairListLit(o.hor) + " " + pairListLit(o.folds) + ") mcl 0 0)";
          string hubSet = "(b3T2HubSet " + b3t2SubLit(sub) + ")";
          emitAddSecond(cutOut, tag, 41, o.lk, 5, 4, initExpr, hubSet, rt);
          cutSubs.push_back({sub, tag});
        } else {
          string cs; emitTerm(cs, rt);
          uncutSubs.push_back({sub, cs, nc});
        }
      }
    }

    cutOut += "def cutSpecs : List B3T2Spec := [\n";
    for (size_t k = 0; k < cutSubs.size(); k++)
      cutOut += "  " + b3t2SubLit(cutSubs[k].first) + (k + 1 < cutSubs.size() ? ",\n" : "]\n\n");
    if (cutSubs.empty()) cutOut += "]\n\n";
    cutOut += "theorem refuted_cut (s : B3T2Spec) (hs : s ∈ cutSpecs) (p : ℕ) (hp : p ∈ b3T2HubSet s) :\n"
              "    Refuted 41 [(s.1, 5), (p, 4)]\n"
              "      (init 41 (MergedChart.E [(s.1, 2)] s.2.1 s.2.2.1) mcl 0 0) := by\n"
              "  simp only [cutSpecs, List.mem_cons, List.not_mem_nil, or_false] at hs\n";
    if (!cutSubs.empty()) {
      cutOut += "  rcases hs with";
      for (size_t k = 0; k < cutSubs.size(); k++) cutOut += (k ? " | rfl" : " rfl");
      cutOut += "\n  exacts [\n";
      for (size_t k = 0; k < cutSubs.size(); k++)
        cutOut += "    " + cutSubs[k].second + " p hp" + (k + 1 < cutSubs.size() ? ",\n" : "]\n\n");
    } else {
      cutOut += "  cases hs\n\n";
    }
    cutOut += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T2_Cut\n";
    writeFile(outdir + "/CertsB3T2_Cut.lean", cutOut);

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T2_Cut\n\n"
                 "/-!\n# Kernel-checked certificates for `MixedHub41` (`b₃ = 1, t = 2`)\n\n"
                 "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T2\n\n"
                 "open Completion MergedChart MixedHub41.Defs CertsB3T2_Cut\n\n"
                 "abbrev B3T2Orb := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                 "noncomputable def checkB3T2Entry (entry : B3T2Spec × Cert) : Bool :=\n"
                 "  let (lk, hor, folds, _) := entry.1\n"
                 "  let st := init 41 (MergedChart.E [(lk, 2)] hor folds) mcl 0 0\n"
                 "  check 41 [] [(lk, 5)] entry.2 st.1 st.2.1 st.2.2 &&\n"
                 "  (b3T2HubSet entry.1).all fun p => !mentions entry.2 p\n\n";
    int nChunks = 0; size_t pos = 0;
    while (pos < uncutSubs.size()) {
      int acc = 0; size_t start = pos;
      while (pos < uncutSubs.size() && (pos == start || (acc + uncutSubs[pos].nc <= 3500 && pos - start < 40))) {
        acc += uncutSubs[pos].nc; pos++;
      }
      string cn = "b3t2Chunk" + to_string(nChunks);
      out += "noncomputable def " + cn + " : List (B3T2Spec × Cert) := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  (" + b3t2SubLit(uncutSubs[i].sub) + ",\n   " + uncutSubs[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "def " + cn + "Specs : List B3T2Spec := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  " + b3t2SubLit(uncutSubs[i].sub) + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "private theorem " + cn + "Specs_eq : " + cn + "Specs = " + cn + ".map Prod.fst := rfl\n";
      out += "theorem " + cn + "_ok : " + cn + ".all checkB3T2Entry = true := by decide +kernel\n\n";
      nChunks++;
    }
    out += "def allB3T2Specs : List B3T2Spec :=\n  cutSpecs";
    for (int k = 0; k < nChunks; k++) out += " ++ b3t2Chunk" + to_string(k) + "Specs";
    out += "\n\ndef orbitsB3T2 : List B3T2Orb := [\n";
    for (size_t k = 0; k < orbsB3T2.size(); k++)
      out += "  " + b3t2OrbLit(orbsB3T2[k]) + (k + 1 < orbsB3T2.size() ? ",\n" : "]\n\n");
    out += "private theorem refuted_of_chunk {xs : List (B3T2Spec × Cert)}\n"
           "    (hok : xs.all checkB3T2Entry = true) {s : B3T2Spec} (hs : s ∈ xs.map Prod.fst)\n"
           "    (p : ℕ) (hp : p ∈ b3T2HubSet s) :\n"
           "    Refuted 41 [(s.1, 5), (p, 4)]\n"
           "      (init 41 (MergedChart.E [(s.1, 2)] s.2.1 s.2.2.1) mcl 0 0) := by\n"
           "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
           "  have he := List.all_eq_true.mp hok _ hmem\n"
           "  dsimp only [checkB3T2Entry, init] at he\n"
           "  simp only [Bool.and_eq_true] at he\n"
           "  have hnm : mentions c p = false := by simpa using List.all_eq_true.mp he.2 p hp\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ (check_add_second _ _ _ hnm he.1)\n\n"
           "theorem refuted_spec (s : B3T2Spec) (hs : s ∈ allB3T2Specs) (p : ℕ) (hp : p ∈ b3T2HubSet s) :\n"
           "    Refuted 41 [(s.1, 5), (p, 4)]\n"
           "      (init 41 (MergedChart.E [(s.1, 2)] s.2.1 s.2.2.1) mcl 0 0) := by\n"
           "  simp only [allB3T2Specs, List.mem_append] at hs\n";
    string pat = "hc";
    for (int k = 0; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    out += "  rcases hs with " + pat + "\n"
           "  · exact refuted_cut s hc p hp\n";
    for (int k = 0; k < nChunks; k++)
      out += "  · rw [b3t2Chunk" + to_string(k) + "Specs_eq] at h" + to_string(k) +
             "; exact refuted_of_chunk b3t2Chunk" + to_string(k) + "_ok h" + to_string(k) + " p hp\n";
    out += "\ntheorem b3t2_covers : ∀ o ∈ orbitsB3T2,\n"
           "    let (lk, hor, folds) := o\n"
           "    let miss := 7 ^^^ mKBranchCov lk hor\n"
           "    if miss != 0 then\n"
           "      (mRimByMask 41 [(lk, 2)] hor folds miss).isEmpty || (lk, hor, folds, 0) ∈ allB3T2Specs\n"
           "    else\n"
           "      [1, 2, 3, 4].all fun cls =>\n"
           "        (mRimByClass 41 [(lk, 2)] hor folds cls).isEmpty || (lk, hor, folds, cls) ∈ allB3T2Specs := by decide +kernel\n\n"
           "theorem refuted_b3t2 (lk : ℕ) (hor folds : List (ℕ × ℕ))\n"
           "    (hmem : (lk, hor, folds) ∈ orbitsB3T2) (p : ℕ) (hp : p ∈ mAllRim 41)\n"
           "    (hmask : (mRimMask [(lk, 2)] hor folds p &&& (7 ^^^ mKBranchCov lk hor)) == (7 ^^^ mKBranchCov lk hor)) :\n"
           "    Refuted 41 [(lk, 5), (p, 4)] (init 41 (MergedChart.E [(lk, 2)] hor folds) mcl 0 0) := by\n"
           "  have hcov := b3t2_covers (lk, hor, folds) hmem\n"
           "  dsimp only at hcov\n"
           "  by_cases hm : (7 ^^^ mKBranchCov lk hor) ≠ 0\n"
           "  · have hm' : ((7 ^^^ mKBranchCov lk hor) != 0) = true := by simp [hm]\n"
           "    simp only [hm', ↓reduceIte] at hcov\n"
           "    have hpM : p ∈ mRimByMask 41 [(lk, 2)] hor folds (7 ^^^ mKBranchCov lk hor) :=\n"
           "      List.mem_filter.mpr ⟨hp, hmask⟩\n"
           "    have hne : (mRimByMask 41 [(lk, 2)] hor folds (7 ^^^ mKBranchCov lk hor)).isEmpty = false := by\n"
           "      cases heq : mRimByMask 41 [(lk, 2)] hor folds (7 ^^^ mKBranchCov lk hor)\n"
           "      · rw [heq] at hpM; cases hpM\n"
           "      · rfl\n"
           "    simp only [hne, Bool.false_or, decide_eq_true_eq] at hcov\n"
           "    exact refuted_spec (lk, hor, folds, 0) hcov p (by simpa [b3T2HubSet] using hpM)\n"
           "  · have hm0 : (7 ^^^ mKBranchCov lk hor) = 0 := Classical.not_not.mp hm\n"
           "    have hm' : ((7 ^^^ mKBranchCov lk hor) != 0) = false := by simp [hm0]\n"
           "    simp only [hm', Bool.false_eq_true, ↓reduceIte] at hcov\n"
           "    set cls := mRimMask [(lk, 2)] hor folds p\n"
           "    have hcls : cls ∈ [1, 2, 3, 4] := by\n"
           "      dsimp only [cls, mRimMask, MixedHub43.Defs.mLabelMask]\n"
           "      split_ifs <;> simp\n"
           "    have hcls_ne : (cls == 0) = false := by\n"
           "      rcases List.mem_cons.mp hcls with h | h\n"
           "      · rw [h]; rfl\n"
           "      · rcases List.mem_cons.mp h with h | h\n"
           "        · rw [h]; rfl\n"
           "        · rcases List.mem_cons.mp h with h | h\n"
           "          · rw [h]; rfl\n"
           "          · rcases List.mem_cons.mp h with h | h\n"
           "            · rw [h]; rfl\n"
           "            · cases h\n"
           "    have hcl := List.all_eq_true.mp hcov cls hcls\n"
           "    have hpC : p ∈ mRimByClass 41 [(lk, 2)] hor folds cls :=\n"
           "      List.mem_filter.mpr ⟨hp, by simp [cls]⟩\n"
           "    have hne : (mRimByClass 41 [(lk, 2)] hor folds cls).isEmpty = false := by\n"
           "      cases heq : mRimByClass 41 [(lk, 2)] hor folds cls\n"
           "      · rw [heq] at hpC; cases hpC\n"
           "      · rfl\n"
           "    simp only [hne, Bool.false_or, decide_eq_true_eq] at hcl\n"
           "    exact refuted_spec (lk, hor, folds, cls) hcl p (by simpa [b3T2HubSet, hcls_ne] using hpC)\n\n"
           "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T2\n";
    writeFile(outdir + "/CertsB3T2.lean", out);
    fprintf(stderr, "U-M41 step4a (b3=1,t=2): %zu orbs (%zu cut + %zu uncut, %d chunks), %lld nodes\n",
            orbsB3T2.size(), cutSubs.size(), uncutSubs.size(), nChunks, sNodes);

    // NormalizeB3T2.lean
    string nout = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T2\n\n"
                  "/-!\n# Precomputed orbit normalization tables for `MixedHub41` (`b₃ = 1, t = 2`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeB3T2\n\n"
                  "open MergedChart MixedHub43.Defs MixedHub41.Defs CertsB3T2\n\n";
    nout += "def lookupB3T2_lk (lk : ℕ) : ℕ × ℕ :=\n  match lk with\n";
    for (int lk = 10; lk < 21; lk++) {
      int fc = -1, rep = 10;
      for (int r : {10, 11, 12, 17})
        for (int c = 0; c < 64 && fc < 0; c++) if (mcAut(c, r) == lk) { fc = c; rep = r; }
      assert(fc >= 0);
      nout += "  | " + to_string(lk) + " => (" + to_string(fc) + ", " + to_string(rep) + ")\n";
    }
    nout += "  | _ => (0, 10)\n\n"
            "theorem lookupB3T2_lk_ok : ∀ lk ∈ mparents,\n"
            "    let r := lookupB3T2_lk lk\n"
            "    r.2 ∈ [10, 11, 12, 17] ∧ mAut r.1 r.2 = lk := by decide +kernel\n\n";
    {
      map<int, string> mt;
      for (auto& [key, cr] : tbl1h1f) {
        auto [lk, a, b, u, v] = key;
        int lki = (lk == 10 ? 0 : (lk == 11 ? 1 : (lk == 12 ? 2 : 3)));
        int pk = (((lki * 16 + (a - 10)) * 16 + (b - 10)) * 16 + (u - 10)) * 16 + (v - 10);
        mt[pk] = "(" + to_string(cr.first) + ", " + b3t2OrbLit(orbsB3T2[cr.second]) + ")";
      }
      nout += "noncomputable def lookupB3T2_1h1f (lk a b u v : ℕ) : ℕ × B3T2Orb :=\n"
              "  let lki := if lk == 10 then 0 else if lk == 11 then 1 else if lk == 12 then 2 else 3\n";
      emitTwoLevelMatch(nout, "(((lki * 16 + (a - 10)) * 16 + (b - 10)) * 16 + (u - 10)) * 16 + (v - 10)",
                        mt, "(0, (10, [], []))", 256);
      nout += "theorem lookupB3T2_1h1f_ok : ∀ lk ∈ [10, 11, 12, 17], ∀ e ∈ allMTreePairs, ∀ f ∈ validMFolds,\n"
              "    mB3T2Valid lk [e] [f] = true →\n"
              "    let r := lookupB3T2_1h1f lk e.1 e.2 f.1 f.2\n"
              "    r.2 ∈ orbitsB3T2 ∧ r.2.1 = lk ∧ mAut r.1 lk = lk ∧\n"
              "    mapsEdgeSet (mAut r.1) r.2.2.1 [e] = true ∧\n"
              "    mapsEdgeSet (mAut r.1) r.2.2.2 [f] = true := by decide +kernel\n\n";
    }
    {
      map<int, string> mt;
      for (auto& [key, cr] : tbl0h3f) {
        auto [lk, i, j, k] = key;
        int lki = (lk == 10 ? 0 : (lk == 11 ? 1 : (lk == 12 ? 2 : 3)));
        int pk = ((lki * 8 + i) * 8 + j) * 8 + k;
        mt[pk] = "(" + to_string(cr.first) + ", " + b3t2OrbLit(orbsB3T2[cr.second]) + ")";
      }
      nout += "noncomputable def lookupB3T2_0h3f (lk i j k : ℕ) : ℕ × B3T2Orb :=\n"
              "  let lki := if lk == 10 then 0 else if lk == 11 then 1 else if lk == 12 then 2 else 3\n";
      emitTwoLevelMatch(nout, "((lki * 8 + i) * 8 + j) * 8 + k", mt, "(0, (10, [], []))", 64);
      nout += "private theorem lookupB3T2_0h3f_ok_aux : ∀ lk ∈ [10, 11, 12, 17],\n"
              "    ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, ∀ k ∈ List.range 8,\n"
              "    (decide (i < j) && decide (j < k) &&\n"
              "     mB3T2Valid lk [] [validMFolds.getD i (11, 12), validMFolds.getD j (11, 12), validMFolds.getD k (11, 12)]) = true →\n"
              "    let r := lookupB3T2_0h3f lk i j k\n"
              "    (decide (r.2 ∈ orbitsB3T2) && (r.2.1 == lk) && (mAut r.1 lk == lk) &&\n"
              "     r.2.2.1.isEmpty && mapsEdgeSet (mAut r.1) r.2.2.2\n"
              "       [validMFolds.getD i (11, 12), validMFolds.getD j (11, 12), validMFolds.getD k (11, 12)]) = true := by\n"
              "  decide +kernel\n\n"
              "theorem lookupB3T2_0h3f_ok : ∀ lk ∈ [10, 11, 12, 17],\n"
              "    ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, ∀ k ∈ List.range 8, i < j → j < k →\n"
              "    let fs := [validMFolds.getD i (11, 12), validMFolds.getD j (11, 12), validMFolds.getD k (11, 12)]\n"
              "    mB3T2Valid lk [] fs = true →\n"
              "    let r := lookupB3T2_0h3f lk i j k\n"
              "    r.2 ∈ orbitsB3T2 ∧ r.2.1 = lk ∧ mAut r.1 lk = lk ∧\n"
              "    r.2.2.1 = [] ∧ mapsEdgeSet (mAut r.1) r.2.2.2 fs = true := by\n"
              "  intro lk hlk i hi j hj k hk hij hjk fs hval\n"
              "  have h := lookupB3T2_0h3f_ok_aux lk hlk i hi j hj k hk\n"
              "    (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hij, hjk⟩, hval⟩)\n"
              "  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at h\n"
              "  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩\n\n";
    }
    nout += "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeB3T2\n";
    writeFile(outdir + "/NormalizeB3T2.lean", nout);
  }

  // ==================== 4b. CertsT2_*.lean & NormalizeT2_*.lean ====================
  {
    long long sNodes = 0;
    struct T2Orb { vector<pair<int, int>> hor, folds; };
    vector<T2Orb> orbsT2;
    vector<int> stabT2;
    for (int c = 0; c < 512; c++) if (tcFullAut(c, 14) == 14 && tcFullAut(c, 18) == 18) stabT2.push_back(c);

    map<tuple<int, int, int>, pair<int, int>> tbl3h1f;
    map<tuple<int, int, int, int>, pair<int, int>> tbl2h3f;
    auto idxHorT2 = [&](pair<int, int> e) -> int {
      auto it = find(horT2_41.begin(), horT2_41.end(), e);
      return it == horT2_41.end() ? -1 : (int)(it - horT2_41.begin());
    };
    auto idxFAC = [&](pair<int, int> f) -> int {
      auto it = find(foldsAC.begin(), foldsAC.end(), f);
      return it == foldsAC.end() ? -1 : (int)(it - foldsAC.begin());
    };
    auto idxFA = [&](pair<int, int> f) -> int {
      auto it = find(foldsA.begin(), foldsA.end(), f);
      return it == foldsA.end() ? -1 : (int)(it - foldsA.begin());
    };
    auto idxFC = [&](pair<int, int> f) -> int {
      auto it = find(foldsC.begin(), foldsC.end(), f);
      return it == foldsC.end() ? -1 : (int)(it - foldsC.begin());
    };

    // (3, 1)
    int nH2 = (int)horT2_41.size();
    for (int ei = 0; ei < nH2; ei++) for (int ej = ei + 1; ej < nH2; ej++)
      for (int fi = 0; fi < 8; fi++) {
        vector<pair<int, int>> hor = {{14, 18}, horT2_41[ei], horT2_41[ej]};
        sort(hor.begin(), hor.end());
        vector<pair<int, int>> fs = {foldsAC[fi]};
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(41, {{18, 2}}, hor, fs, E, br)) continue;
        if (tbl3h1f.count({ei, ej, fi})) continue;
        int repIdx = (int)orbsT2.size();
        orbsT2.push_back({hor, fs});
        for (int c : stabT2) {
          auto ihor = mapList(c, hor);
          auto ifd = mapEdge(c, fs[0]);
          int nfi = idxFAC(ifd);
          if (nfi < 0) continue;
          vector<int> others; bool has1418 = false;
          for (auto e : ihor) {
            if (e == make_pair(14, 18)) has1418 = true;
            else { int id = idxHorT2(e); if (id >= 0) others.push_back(id); }
          }
          if (has1418 && others.size() == 2) {
            sort(others.begin(), others.end());
            if (others[0] < others[1] && !tbl3h1f.count({others[0], others[1], nfi}))
              tbl3h1f[{others[0], others[1], nfi}] = {c, repIdx};
          }
        }
      }
    // (2, 3)
    for (int ei = 0; ei < nH2; ei++) for (int ai = 0; ai < 4; ai++)
      for (int ci = 0; ci < 4; ci++) for (int cj = ci + 1; cj < 4; cj++) {
        vector<pair<int, int>> fs = {foldsA[ai], foldsC[ci], foldsC[cj]};
        if (hasDisjointFoldsU(fs, [](int u) { return (u - 10) / 4; })) continue;
        vector<pair<int, int>> hor = {{14, 18}, horT2_41[ei]};
        sort(hor.begin(), hor.end());
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(41, {{18, 2}}, hor, fs, E, br)) continue;
        if (tbl2h3f.count({ei, ai, ci, cj})) continue;
        int repIdx = (int)orbsT2.size();
        orbsT2.push_back({hor, fs});
        for (int c : stabT2) {
          auto ihor = mapList(c, hor);
          auto ifs = mapList(c, fs);
          int oei = -1; bool has1418 = false;
          for (auto e : ihor) {
            if (e == make_pair(14, 18)) has1418 = true;
            else oei = idxHorT2(e);
          }
          if (!has1418 || oei < 0) continue;
          int nai = idxFA(ifs[0]), nci = idxFC(ifs[1]), ncj = idxFC(ifs[2]);
          if (nai >= 0 && nci >= 0 && ncj >= 0 && nci < ncj && !tbl2h3f.count({oei, nai, nci, ncj}))
            tbl2h3f[{oei, nai, nci, ncj}] = {c, repIdx};
        }
      }

    struct T2Item { T2Orb orb; string cs; int nc; };
    vector<T2Item> baseItems, realItems;
    for (auto& o : orbsT2) {
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(41, {{18, 2}}, o.hor, o.folds, E, br));
      U ign = 0; for (int v = 22; v < 41; v++) if (br[v] == 1) ign |= bit(v);
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 22, {{18, 5}}, ign, 4, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      if (nc == 1) baseItems.push_back({o, cs, nc});
      else realItems.push_back({o, cs, nc});
    }

    map<pair<vector<pair<int, int>>, vector<pair<int, int>>>, string> chunkMap;
    auto emitT2File = [&](const string& modName, const string& prefix, const vector<T2Item>& vec,
                          int maxChunkNodes, int maxChunkItems) {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                   "/-!\n# Kernel-checked certificates for `MixedHub41` (`b₃ = 0, t = 2`, `" + modName + "`)\n\n"
                   "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41." + modName + "\n\n"
                   "open Completion TreeChart\n\n"
                   "abbrev T2Spec := List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                   "noncomputable def checkT2Entry (entry : T2Spec × Cert) : Bool :=\n"
                   "  let (hor, folds) := entry.1\n"
                   "  let st := init 41 (TreeChart.E [(18, 2)] hor folds) cl 0 0\n"
                   "  check 41 [] [(18, 5)] entry.2 st.1 st.2.1 st.2.2 &&\n"
                   "  (branchRim 41 [(18, 2)] hor folds 1).all fun p => !mentions entry.2 p\n\n";
      int nChunks = 0; size_t pos = 0;
      while (pos < vec.size()) {
        int acc = 0; size_t start = pos;
        while (pos < vec.size() && (pos == start || (acc + vec[pos].nc <= maxChunkNodes && (int)(pos - start) < maxChunkItems))) {
          acc += vec[pos].nc; pos++;
        }
        string cn = prefix + "Chunk" + to_string(nChunks);
        out += "noncomputable def " + cn + " : List (T2Spec × Cert) := [\n";
        for (size_t i = start; i < pos; i++)
          out += "  ((" + pairListLit(vec[i].orb.hor) + ", " + pairListLit(vec[i].orb.folds) + "),\n   " +
                 vec[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
        out += "def " + cn + "Orbits : List T2Spec := [\n";
        for (size_t i = start; i < pos; i++) {
          chunkMap[{vec[i].orb.hor, vec[i].orb.folds}] = modName + "." + cn + "Orbits";
          out += "  (" + pairListLit(vec[i].orb.hor) + ", " + pairListLit(vec[i].orb.folds) + ")" +
                 (i + 1 < pos ? ",\n" : "]\n\n");
        }
        out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
        out += "theorem " + cn + "_ok : " + cn + ".all checkT2Entry = true := by decide +kernel\n\n";
        nChunks++;
      }
      out += "def orbits : List T2Spec :=\n  ";
      for (int k = 0; k < nChunks; k++) out += (k ? " ++ " : "") + prefix + "Chunk" + to_string(k) + "Orbits";
      if (nChunks == 0) out += "[]";
      out += "\n\n";
      out += "private theorem refuted_of_chunk {xs : List (T2Spec × Cert)}\n"
             "    (hok : xs.all checkT2Entry = true) {s : T2Spec} (hs : s ∈ xs.map Prod.fst)\n"
             "    (p : ℕ) (hp : p ∈ branchRim 41 [(18, 2)] s.1 s.2 1) :\n"
             "    Refuted 41 [(18, 5), (p, 4)] (init 41 (TreeChart.E [(18, 2)] s.1 s.2) cl 0 0) := by\n"
             "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
             "  have he := List.all_eq_true.mp hok _ hmem\n"
             "  dsimp only [checkT2Entry, init] at he\n"
             "  simp only [Bool.and_eq_true] at he\n"
             "  have hnm : mentions c p = false := by simpa using List.all_eq_true.mp he.2 p hp\n"
             "  exact check_sound (R := []) refuted_nil c _ _ _ (check_add_second _ _ _ hnm he.1)\n\n"
             "theorem refuted (s : T2Spec) (hs : s ∈ orbits)\n"
             "    (p : ℕ) (hp : p ∈ branchRim 41 [(18, 2)] s.1 s.2 1) :\n"
             "    Refuted 41 [(18, 5), (p, 4)] (init 41 (TreeChart.E [(18, 2)] s.1 s.2) cl 0 0) := by\n"
             "  simp only [orbits, List.mem_append] at hs\n";
      string pat = "h0";
      for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
      out += "  rcases hs with " + pat + "\n";
      for (int k = 0; k < nChunks; k++)
        out += "  · rw [" + prefix + "Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
               "; exact refuted_of_chunk " + prefix + "Chunk" + to_string(k) + "_ok h" + to_string(k) + " p hp\n";
      out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub41." + modName + "\n";
      writeFile(outdir + "/" + modName + ".lean", out);
    };
    emitT2File("CertsT2_Base", "base", baseItems, 1000, 40);
    emitT2File("CertsT2_Real", "real", realItems, 3500, 40);

    vector<string> chunkNames; map<string, int> chunkIdOf;
    for (auto& [sp, nm] : chunkMap)
      if (!chunkIdOf.count(nm)) { chunkIdOf[nm] = (int)chunkNames.size(); chunkNames.push_back(nm); }

    string asmOut = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT2_Base\n"
                    "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT2_Real\n\n"
                    "/-!\n# Assembly of `MixedHub41` (`b₃ = 0, t = 2`) certificates\n\n"
                    "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                    "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT2\n\n"
                    "open Completion TreeChart\n\n"
                    "abbrev T2Spec := List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                    "def orbitsT2 : List T2Spec := CertsT2_Base.orbits ++ CertsT2_Real.orbits\n\n"
                    "def chunkOf (id : ℕ) : List T2Spec :=\n  match id with\n";
    for (size_t k = 0; k < chunkNames.size(); k++)
      asmOut += "  | " + to_string(k) + " => " + chunkNames[k] + "\n";
    asmOut += "  | _ => []\n\n"
              "theorem mem_orbitsT2_of_chunk (id : ℕ) {s : T2Spec} (h : s ∈ chunkOf id) : s ∈ orbitsT2 := by\n"
              "  simp only [orbitsT2, CertsT2_Base.orbits, CertsT2_Real.orbits, List.mem_append]\n"
              "  match id, h with\n";
    for (size_t k = 0; k < chunkNames.size(); k++)
      asmOut += "  | " + to_string(k) + ", h => simp only [chunkOf] at h; simp [h]\n";
    asmOut += "  | _ + " + to_string(chunkNames.size()) + ", h => simp [chunkOf] at h\n\n"
              "theorem refuted_t2 (s : T2Spec) (hs : s ∈ orbitsT2)\n"
              "    (p : ℕ) (hp : p ∈ branchRim 41 [(18, 2)] s.1 s.2 1) :\n"
              "    Refuted 41 [(18, 5), (p, 4)] (init 41 (TreeChart.E [(18, 2)] s.1 s.2) cl 0 0) := by\n"
              "  rcases List.mem_append.mp hs with h | h\n"
              "  · exact CertsT2_Base.refuted s h p hp\n"
              "  · exact CertsT2_Real.refuted s h p hp\n\n"
              "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT2\n";
    writeFile(outdir + "/CertsT2.lean", asmOut);
    fprintf(stderr, "U-M41 step4b (b3=0,t=2): %zu total (%zu base + %zu real, %zu chunks), %lld nodes\n",
            orbsT2.size(), baseItems.size(), realItems.size(), chunkNames.size(), sNodes);

    auto cidFor = [&](const T2Orb& o) -> int {
      auto it = chunkMap.find({o.hor, o.folds});
      assert(it != chunkMap.end());
      return chunkIdOf[it->second];
    };

    // NormalizeT2_A.lean (3h1f)
    string na = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT2\n\n"
                "/-!\n# Precomputed orbit normalization table for `MixedHub41` (`b₃ = 0, t = 2`, `3h1f`)\n\n"
                "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT2_A\n\n"
                "open RootedTree TreeChart MixedHub43.Defs MixedHub41.Defs CertsT2\n\n";
    {
      int nParts = (nH2 + 3) / 4;
      for (int p = 0; p < nParts; p++) {
        map<int, string> mt;
        for (auto& [key, cr] : tbl3h1f) {
          auto [ei, ej, fi] = key;
          if (ei / 4 != p) continue;
          auto& o = orbsT2[cr.second];
          mt[(ei * 64 + ej) * 8 + fi] = "((" + to_string(cr.first) + ", " + to_string(cidFor(o)) + "), (" +
                                        pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
        }
        na += "private noncomputable def lookupT2_3h1f_p" + to_string(p) + " (ei ej fi : ℕ) : (ℕ × ℕ) × T2Spec :=\n";
        emitTwoLevelMatch(na, "(ei * 64 + ej) * 8 + fi", mt, "((0, 0), ([], []))", 512);
      }
      na += "noncomputable def lookupT2_3h1f (ei ej fi : ℕ) : (ℕ × ℕ) × T2Spec :=\n"
            "  match ei / 4 with\n";
      for (int p = 0; p < nParts; p++)
        na += "  | " + to_string(p) + " => lookupT2_3h1f_p" + to_string(p) + " ei ej fi\n";
      na += "  | _ => ((0, 0), ([], []))\n\n";
      for (int s = 0; s < nParts; s++) {
        int lo = s * 4, hi = min(nH2, (s + 1) * 4);
        na += "private theorem lookupT2_3h1f_ok_" + to_string(s) + " : ∀ ei ∈ (List.range " + to_string(hi - lo) +
              ").map (· + " + to_string(lo) + "), ∀ ej ∈ List.range " + to_string(nH2) + ", ei < ej →\n"
              "    ∀ fi ∈ List.range 8,\n"
              "    let e₁ := allHorT2_41.getD ei (10, 14); let e₂ := allHorT2_41.getD ej (10, 14)\n"
              "    let fd := foldsAC.getD fi (10, 12)\n"
              "    isFeas [(18, 2)] [(14, 18), e₁, e₂] [fd] = true →\n"
              "    let r := lookupT2_3h1f ei ej fi\n"
              "    r.1.1 < 512 ∧ fullAut r.1.1 18 = 18 ∧ r.2 ∈ chunkOf r.1.2 ∧\n"
              "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(14, 18), e₁, e₂] = true ∧\n"
              "    mapsEdgeSet (fullAut r.1.1) r.2.2 [fd] = true := by decide +kernel\n\n";
      }
      na += "theorem lookupT2_3h1f_ok (ei ej fi : ℕ) (hei : ei < " + to_string(nH2) + ") (hej : ej < " + to_string(nH2) + ") (hij : ei < ej) (hfi : fi < 8)\n"
            "    (hf : isFeas [(18, 2)] [(14, 18), allHorT2_41.getD ei (10, 14), allHorT2_41.getD ej (10, 14)]\n"
            "      [foldsAC.getD fi (10, 12)] = true) :\n"
            "    let r := lookupT2_3h1f ei ej fi\n"
            "    r.1.1 < 512 ∧ fullAut r.1.1 18 = 18 ∧ r.2 ∈ orbitsT2 ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(14, 18), allHorT2_41.getD ei (10, 14), allHorT2_41.getD ej (10, 14)] = true ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.2 [foldsAC.getD fi (10, 12)] = true := by\n"
            "  have hej' : ej ∈ List.range " + to_string(nH2) + " := List.mem_range.mpr hej\n"
            "  have hfi' : fi ∈ List.range 8 := List.mem_range.mpr hfi\n"
            "  have hsub : (lookupT2_3h1f ei ej fi).1.1 < 512 ∧ fullAut (lookupT2_3h1f ei ej fi).1.1 18 = 18 ∧\n"
            "      (lookupT2_3h1f ei ej fi).2 ∈ chunkOf (lookupT2_3h1f ei ej fi).1.2 ∧\n"
            "      mapsEdgeSet (fullAut (lookupT2_3h1f ei ej fi).1.1) (lookupT2_3h1f ei ej fi).2.1\n"
            "        [(14, 18), allHorT2_41.getD ei (10, 14), allHorT2_41.getD ej (10, 14)] = true ∧\n"
            "      mapsEdgeSet (fullAut (lookupT2_3h1f ei ej fi).1.1) (lookupT2_3h1f ei ej fi).2.2\n"
            "        [foldsAC.getD fi (10, 12)] = true := by\n"
            "    match hq : ei / 4 with\n";
      for (int s = 0; s < nParts; s++) {
        int lo = s * 4;
        na += "    | " + to_string(s) + " => exact lookupT2_3h1f_ok_" + to_string(s) +
              " ei (List.mem_map.mpr ⟨ei - " + to_string(lo) + ", List.mem_range.mpr (by omega), by omega⟩) ej hej' hij fi hfi' hf\n";
      }
      na += "    | _ + " + to_string(nParts) + " => omega\n"
            "  exact ⟨hsub.1, hsub.2.1, mem_orbitsT2_of_chunk _ hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩\n\n"
            "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT2_A\n";
    }
    writeFile(outdir + "/NormalizeT2_A.lean", na);

    // NormalizeT2_B.lean (2h3f)
    string nb = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT2\n\n"
                "/-!\n# Precomputed orbit normalization table for `MixedHub41` (`b₃ = 0, t = 2`, `2h3f`)\n\n"
                "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT2_B\n\n"
                "open RootedTree TreeChart MixedHub43.Defs MixedHub41.Defs CertsT2\n\n";
    {
      map<int, string> mt;
      for (auto& [key, cr] : tbl2h3f) {
        auto [ei, ai, ci, cj] = key;
        auto& o = orbsT2[cr.second];
        mt[((ei * 4 + ai) * 4 + ci) * 4 + cj] = "((" + to_string(cr.first) + ", " + to_string(cidFor(o)) + "), (" +
                                               pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
      }
      nb += "noncomputable def lookupT2_2h3f (ei ai ci cj : ℕ) : (ℕ × ℕ) × T2Spec :=\n";
      emitTwoLevelMatch(nb, "((ei * 4 + ai) * 4 + ci) * 4 + cj", mt, "((0, 0), ([], []))", 64);
    }
    nb += "theorem lookupT2_2h3f_ok_chunk : ∀ ei ∈ List.range " + to_string(nH2) + ", ∀ ai ∈ List.range 4,\n"
          "    ∀ ci ∈ List.range 4, ∀ cj ∈ List.range 4, ci < cj →\n"
          "    let e := allHorT2_41.getD ei (10, 14)\n"
          "    let fs := [foldsA.getD ai (10, 12), foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)]\n"
          "    hasDisjointFoldsTree fs = false → isFeas [(18, 2)] [(14, 18), e] fs = true →\n"
          "    let r := lookupT2_2h3f ei ai ci cj\n"
          "    r.1.1 < 512 ∧ fullAut r.1.1 18 = 18 ∧ r.2 ∈ chunkOf r.1.2 ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(14, 18), e] = true ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.2 fs = true := by decide +kernel\n\n"
          "theorem lookupT2_2h3f_ok (ei ai ci cj : ℕ) (hei : ei < " + to_string(nH2) + ") (hai : ai < 4) (hci : ci < 4) (hcj : cj < 4)\n"
          "    (hcc : ci < cj)\n"
          "    (hnd : hasDisjointFoldsTree [foldsA.getD ai (10, 12), foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)] = false)\n"
          "    (hf : isFeas [(18, 2)] [(14, 18), allHorT2_41.getD ei (10, 14)]\n"
          "      [foldsA.getD ai (10, 12), foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)] = true) :\n"
          "    let r := lookupT2_2h3f ei ai ci cj\n"
          "    r.1.1 < 512 ∧ fullAut r.1.1 18 = 18 ∧ r.2 ∈ orbitsT2 ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(14, 18), allHorT2_41.getD ei (10, 14)] = true ∧\n"
          "    mapsEdgeSet (fullAut r.1.1) r.2.2 [foldsA.getD ai (10, 12), foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)] = true := by\n"
          "  have hsub := lookupT2_2h3f_ok_chunk ei (List.mem_range.mpr hei) ai (List.mem_range.mpr hai)\n"
          "    ci (List.mem_range.mpr hci) cj (List.mem_range.mpr hcj) hcc hnd hf\n"
          "  exact ⟨hsub.1, hsub.2.1, mem_orbitsT2_of_chunk _ hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩\n\n"
          "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT2_B\n";
    writeFile(outdir + "/NormalizeT2_B.lean", nb);
  }

  // ==================== 5b & 6. CertsB3T13.lean & NormalizeB3T13.lean ====================
  {
    long long sNodes = 0;
    struct B3T3Orb { int lh, lk; vector<pair<int, int>> hor; };
    vector<B3T3Orb> orbsB3T3;
    map<tuple<int, int, int, int>, pair<int, int>> tblB3T3;
    auto idxMHor = [&](pair<int, int> e) -> int {
      auto it = find(mAllHor.begin(), mAllHor.end(), e);
      return it == mAllHor.end() ? -1 : (int)(it - mAllHor.begin());
    };
    int nMH = (int)mAllHor.size();
    for (int lh = 10; lh < 21; lh++) for (int lk = 10; lk < 21; lk++) if (lh != lk) {
      int wmask = 7 ^ (mLabelMask(lh) | mLabelMask(lk));
      if (wmask == 0) continue;
      for (int ei = 0; ei < nMH; ei++) for (int ej = ei + 1; ej < nMH; ej++) {
        vector<pair<int, int>> hor = {mAllHor[ei], mAllHor[ej]};
        int hcov = mLabelMask(lh), kcov = mLabelMask(lk);
        bool bad = false;
        for (auto [a, b] : hor) {
          if ((mLabelMask(a) & mLabelMask(b) & wmask) != 0) bad = true;
          if (a == lh) hcov |= mLabelMask(b);
          if (b == lh) hcov |= mLabelMask(a);
          if (a == lk) kcov |= mLabelMask(b);
          if (b == lk) kcov |= mLabelMask(a);
        }
        if (bad || (hcov & wmask) != wmask || (kcov & wmask) != wmask) continue;
        vector<pair<int, int>> E;
        if (!buildMergedChart(41, {{lh, 1}, {lk, 2}}, hor, {}, E)) continue;
        auto key = make_tuple(lh, lk, ei, ej);
        if (tblB3T3.count(key)) continue;
        int repIdx = (int)orbsB3T3.size();
        orbsB3T3.push_back({lh, lk, hor});
        for (int c = 0; c < 64; c++) {
          int ilh = mcAut(c, lh), ilk = mcAut(c, lk);
          auto ihor = mMapList(c, hor);
          int ii = idxMHor(ihor[0]), jj = idxMHor(ihor[1]);
          if (ii >= 0 && jj >= 0 && ii < jj) {
            auto ik = make_tuple(ilh, ilk, ii, jj);
            if (!tblB3T3.count(ik)) tblB3T3[ik] = {c, repIdx};
          }
        }
      }
    }

    string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for `MixedHub41` (`b₃ = 1`, `t ∈ {1, 3}`)\n\n"
                 "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T13\n\n"
                 "open Completion MergedChart MixedHub41.Defs\n\n";
    // Step 5b: b3=1, t=1, hor=(10, 17), h4 ∈ {10, 17}
    U ignAllM = 0; for (int v = 21; v < 41; v++) ignAllM |= bit(v);
    for (int h4 : {10, 17}) {
      vector<pair<int, int>> E;
      assert(buildMergedChart(41, {{h4, 1}}, {{10, 17}}, {}, E));
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 21, {{h4, 4}}, ignAllM, 16, nc);
      sNodes += nc; totalNodes += nc;
      string initExpr = "(init 41 (MergedChart.E [(" + to_string(h4) + ", 1)] [(10, 17)] []) mcl 0 0)";
      emitAddSecond(out, "ref_b3_t1_" + to_string(h4), 41, h4, 4, 5, initExpr, "(mAllRim 41)", rt);
    }
    // Step 6: b3=1, t=3, 2h0f chunked
    auto b3t3SpecLit = [](const B3T3Orb& o) {
      return "(" + to_string(o.lh) + ", " + to_string(o.lk) + ", " + pairListLit(o.hor) + ")";
    };
    struct B3T3Item { B3T3Orb orb; string cs; int nc; };
    vector<B3T3Item> items;
    for (auto& o : orbsB3T3) {
      vector<pair<int, int>> E;
      assert(buildMergedChart(41, {{o.lh, 1}, {o.lk, 2}}, o.hor, {}, E));
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 21, {{o.lh, 4}, {o.lk, 5}}, 0, 16, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      items.push_back({o, cs, nc});
    }
    out += "abbrev B3T3Spec := ℕ × ℕ × List (ℕ × ℕ)\n\n"
           "noncomputable def checkB3T3Entry (entry : B3T3Spec × Cert) : Bool :=\n"
           "  let (lh, lk, hor) := entry.1\n"
           "  let st := init 41 (MergedChart.E [(lh, 1), (lk, 2)] hor []) mcl 0 0\n"
           "  check 41 [] [(lh, 4), (lk, 5)] entry.2 st.1 st.2.1 st.2.2\n\n";
    int nChunks = 0; size_t pos = 0;
    while (pos < items.size()) {
      int acc = 0; size_t start = pos;
      while (pos < items.size() && (pos == start || (acc + items[pos].nc <= 3500 && pos - start < 40))) {
        acc += items[pos].nc; pos++;
      }
      string cn = "b3t3Chunk" + to_string(nChunks);
      out += "noncomputable def " + cn + " : List (B3T3Spec × Cert) := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  (" + b3t3SpecLit(items[i].orb) + ",\n   " + items[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "def " + cn + "Orbits : List B3T3Spec := [\n";
      for (size_t i = start; i < pos; i++)
        out += "  " + b3t3SpecLit(items[i].orb) + (i + 1 < pos ? ",\n" : "]\n\n");
      out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
      out += "theorem " + cn + "_ok : " + cn + ".all checkB3T3Entry = true := by decide +kernel\n\n";
      nChunks++;
    }
    out += "def orbitsB3T3 : List B3T3Spec :=\n  ";
    for (int k = 0; k < nChunks; k++) out += (k ? " ++ " : "") + string("b3t3Chunk") + to_string(k) + "Orbits";
    out += "\n\n";
    out += "private theorem refuted_of_chunk {xs : List (B3T3Spec × Cert)}\n"
           "    (hok : xs.all checkB3T3Entry = true) {s : B3T3Spec} (hs : s ∈ xs.map Prod.fst) :\n"
           "    Refuted 41 [(s.1, 4), (s.2.1, 5)]\n"
           "      (init 41 (MergedChart.E [(s.1, 1), (s.2.1, 2)] s.2.2 []) mcl 0 0) := by\n"
           "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
           "  have he := List.all_eq_true.mp hok _ hmem\n"
           "  dsimp only [checkB3T3Entry, init] at he\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n"
           "theorem refuted_b3_t3 (s : B3T3Spec) (hs : s ∈ orbitsB3T3) :\n"
           "    Refuted 41 [(s.1, 4), (s.2.1, 5)]\n"
           "      (init 41 (MergedChart.E [(s.1, 1), (s.2.1, 2)] s.2.2 []) mcl 0 0) := by\n"
           "  simp only [orbitsB3T3, List.mem_append] at hs\n";
    string pat = "h0";
    for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    out += "  rcases hs with " + pat + "\n";
    for (int k = 0; k < nChunks; k++)
      out += "  · rw [b3t3Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
             "; exact refuted_of_chunk b3t3Chunk" + to_string(k) + "_ok h" + to_string(k) + "\n";
    out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T13\n";
    writeFile(outdir + "/CertsB3T13.lean", out);
    fprintf(stderr, "U-M41 step5b+6 (b3=1,t1+t3): 2 t1 + %zu t3 (%d chunks), %lld nodes\n",
            orbsB3T3.size(), nChunks, sNodes);

    // NormalizeB3T13.lean
    string nout = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsB3T13\n\n"
                  "/-!\n# Precomputed orbit normalization tables for `MixedHub41` (`b₃ = 1`, `t ∈ {1, 3}`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeB3T13\n\n"
                  "open MergedChart MixedHub43.Defs MixedHub41.Defs CertsB3T13\n\n";
    {
      map<int, string> mt;
      for (auto& [key, cr] : tblB3T3) {
        auto [lh, lk, ei, ej] = key;
        int pk = (((lh - 10) * 16 + (lk - 10)) * 64 + ei) * 64 + ej;
        mt[pk] = "(" + to_string(cr.first) + ", " + b3t3SpecLit(orbsB3T3[cr.second]) + ")";
      }
      nout += "noncomputable def lookupB3T3 (lh lk ei ej : ℕ) : ℕ × B3T3Spec :=\n";
      emitTwoLevelMatch(nout, "(((lh - 10) * 16 + (lk - 10)) * 64 + ei) * 64 + ej",
                        mt, "(0, (10, 17, []))", 4096);
    }
    for (int lh = 10; lh < 21; lh++) {
      for (int half = 0; half < 2; half++) {
        int lo = half == 0 ? 0 : 27, hi = half == 0 ? 27 : 55;
        nout += "private theorem lookupB3T3_ok_" + to_string(lh) + "_" + to_string(half) +
                " : ∀ lk ∈ mparents, lk ≠ " + to_string(lh) + " →\n"
                "    (7 ^^^ (mLabelMask " + to_string(lh) + " ||| mLabelMask lk)) ≠ 0 →\n"
                "    ∀ ei ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "),\n"
                "    ∀ ej ∈ List.range 55, ei < ej →\n"
                "    let e₁ := allMTreePairs.getD ei (10, 11); let e₂ := allMTreePairs.getD ej (10, 11)\n"
                "    mB3T3Valid " + to_string(lh) + " lk [e₁, e₂] = true →\n"
                "    let r := lookupB3T3 " + to_string(lh) + " lk ei ej\n"
                "    r.2 ∈ orbitsB3T3 ∧ mAut r.1 r.2.1 = " + to_string(lh) + " ∧ mAut r.1 r.2.2.1 = lk ∧\n"
                "    mapsEdgeSet (mAut r.1) r.2.2.2 [e₁, e₂] = true := by decide +kernel\n\n";
      }
    }
    nout += "theorem lookupB3T3_ok (lh lk ei ej : ℕ) (hlh : lh ∈ mparents) (hlk : lk ∈ mparents)\n"
            "    (hei : ei < 55) (hej : ej < 55) (hij : ei < ej)\n"
            "    (hv : mB3T3Valid lh lk [allMTreePairs.getD ei (10, 11), allMTreePairs.getD ej (10, 11)] = true) :\n"
            "    let r := lookupB3T3 lh lk ei ej\n"
            "    r.2 ∈ orbitsB3T3 ∧ mAut r.1 r.2.1 = lh ∧ mAut r.1 r.2.2.1 = lk ∧\n"
            "    mapsEdgeSet (mAut r.1) r.2.2.2 [allMTreePairs.getD ei (10, 11), allMTreePairs.getD ej (10, 11)] = true := by\n"
            "  have hne : lk ≠ lh := by\n"
            "    unfold mB3T3Valid at hv; simp only [Bool.and_eq_true, bne_iff_ne] at hv; exact hv.1.1.1.1.1.symm\n"
            "  have hw : (7 ^^^ (mLabelMask lh ||| mLabelMask lk)) ≠ 0 := by\n"
            "    unfold mB3T3Valid at hv; simp only [Bool.and_eq_true, bne_iff_ne] at hv; exact hv.1.1.1.1.2\n"
            "  have hej' : ej ∈ List.range 55 := List.mem_range.mpr hej\n"
            "  have hmem : lh ∈ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by\n"
            "    have := MergedChart.mem_mparents_iff.mp hlh; simp; omega\n"
            "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem\n"
            "  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> by_cases hhalf : ei < 27\n";
    for (int d = 0; d < 11; d++) {
      int lh = 10 + d;
      nout += "  · exact lookupB3T3_ok_" + to_string(lh) + "_0 lk hlk hne hw ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr hhalf, by omega⟩) ej hej' hij hv\n";
      nout += "  · exact lookupB3T3_ok_" + to_string(lh) + "_1 lk hlk hne hw ei (List.mem_map.mpr ⟨ei - 27, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hv\n";
    }
    nout += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeB3T13\n";
    writeFile(outdir + "/NormalizeB3T13.lean", nout);
  }

  // ==================== 7. CertsT3_*.lean & NormalizeT3_*.lean ====================
  {
    long long sNodes = 0;
    struct T3Orb { vector<pair<int, int>> hor, folds; };
    vector<T3Orb> orbsT3;
    vector<int> stabT3;
    for (int c = 0; c < 512; c++) if (tcFullAut(c, 14) == 14 && tcFullAut(c, 18) == 18) stabT3.push_back(c);

    map<tuple<int, int, int, int, int>, pair<int, int>> tblT3_0h4f;
    map<tuple<int, int, int, int>, pair<int, int>> tblT3_1h2f;
    map<tuple<int, int, int>, pair<int, int>> tblT3_2h0f;

    auto idxHorT3 = [&](pair<int, int> e) -> int {
      auto it = find(horT3_41.begin(), horT3_41.end(), e);
      return it == horT3_41.end() ? -1 : (int)(it - horT3_41.begin());
    };
    auto idxFBC = [&](pair<int, int> f) -> int {
      auto it = find(foldsBC.begin(), foldsBC.end(), f);
      return it == foldsBC.end() ? -1 : (int)(it - foldsBC.begin());
    };
    auto idxFB = [&](pair<int, int> f) -> int {
      auto it = find(foldsB.begin(), foldsB.end(), f);
      return it == foldsB.end() ? -1 : (int)(it - foldsB.begin());
    };
    auto idxFC = [&](pair<int, int> f) -> int {
      auto it = find(foldsC.begin(), foldsC.end(), f);
      return it == foldsC.end() ? -1 : (int)(it - foldsC.begin());
    };
    int nH3 = (int)horT3_41.size(); // 52

    // (0, 4): hor = [(10,14), (u,18)], folds = [fb1, fb2, fc1, fc2]
    for (int u : {10, 11, 12}) {
      for (int bi = 0; bi < 4; bi++) for (int bj = bi + 1; bj < 4; bj++)
        for (int ci = 0; ci < 4; ci++) for (int cj = ci + 1; cj < 4; cj++) {
          vector<pair<int, int>> fs = {foldsB[bi], foldsB[bj], foldsC[ci], foldsC[cj]};
          if (hasDisjointFoldsU(fs, [](int v) { return (v - 10) / 4; })) continue;
          vector<pair<int, int>> hor = {{10, 14}, {u, 18}}; sort(hor.begin(), hor.end());
          vector<pair<int, int>> E; vector<int> br;
          if (!buildTreeChart(41, {{14, 1}, {18, 2}}, hor, fs, E, br)) continue;
          if (tblT3_0h4f.count({u, bi, bj, ci, cj})) continue;
          int repIdx = (int)orbsT3.size();
          orbsT3.push_back({hor, fs});
          for (int c : stabT3) {
            auto ihor = mapList(c, hor);
            auto ifs = mapList(c, fs);
            int nu = -1; bool has1014 = false;
            for (auto e : ihor) {
              if (e == make_pair(10, 14)) has1014 = true;
              else if (e.second == 18 && e.first >= 10 && e.first <= 12) nu = e.first;
            }
            if (!has1014 || nu < 0) continue;
            int nbi = idxFB(ifs[0]), nbj = idxFB(ifs[1]), nci = idxFC(ifs[2]), ncj = idxFC(ifs[3]);
            if (nbi >= 0 && nbj >= 0 && nci >= 0 && ncj >= 0 && nbi < nbj && nci < ncj) {
              auto ik = make_tuple(nu, nbi, nbj, nci, ncj);
              if (!tblT3_0h4f.count(ik)) tblT3_0h4f[ik] = {c, repIdx};
            }
          }
        }
    }
    // (1, 2): hor = [(10,14), (u,18), e], folds = [f1, f2] in foldsBC
    for (int u : {10, 11, 12}) {
      for (int ei = 0; ei < nH3; ei++)
        for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
          vector<pair<int, int>> fs = {foldsBC[i], foldsBC[j]};
          if (hasDisjointFoldsU(fs, [](int v) { return (v - 10) / 4; })) continue;
          vector<pair<int, int>> hor = {{10, 14}, {u, 18}, horT3_41[ei]};
          sort(hor.begin(), hor.end());
          vector<pair<int, int>> E; vector<int> br;
          if (!buildTreeChart(41, {{14, 1}, {18, 2}}, hor, fs, E, br)) continue;
          if (tblT3_1h2f.count({u, ei, i, j})) continue;
          int repIdx = (int)orbsT3.size();
          orbsT3.push_back({hor, fs});
          for (int c : stabT3) {
            auto ihor = mapList(c, hor);
            auto ifs = mapList(c, fs);
            int ii = idxFBC(ifs[0]), jj = idxFBC(ifs[1]);
            if (ii < 0 || jj < 0 || ii >= jj) continue;
            int nu = -1, oei = -1; bool has1014 = false;
            for (auto e : ihor) {
              if (e == make_pair(10, 14)) has1014 = true;
              else if (e.second == 18 && e.first >= 10 && e.first <= 12) nu = e.first;
              else oei = idxHorT3(e);
            }
            if (has1014 && nu >= 0 && oei >= 0) {
              auto ik = make_tuple(nu, oei, ii, jj);
              if (!tblT3_1h2f.count(ik)) tblT3_1h2f[ik] = {c, repIdx};
            }
          }
        }
    }
    // (2, 0): hor = [(10,14), (u,18), e1, e2], folds = []
    for (int u : {10, 11, 12}) {
      for (int ei = 0; ei < nH3; ei++) for (int ej = ei + 1; ej < nH3; ej++) {
        vector<pair<int, int>> hor = {{10, 14}, {u, 18}, horT3_41[ei], horT3_41[ej]};
        sort(hor.begin(), hor.end());
        vector<pair<int, int>> E; vector<int> br;
        if (!buildTreeChart(41, {{14, 1}, {18, 2}}, hor, {}, E, br)) continue;
        if (tblT3_2h0f.count({u, ei, ej})) continue;
        int repIdx = (int)orbsT3.size();
        orbsT3.push_back({hor, {}});
        for (int c : stabT3) {
          auto ihor = mapList(c, hor);
          int nu = -1; bool has1014 = false; vector<int> others;
          for (auto e : ihor) {
            if (e == make_pair(10, 14)) has1014 = true;
            else if (e.second == 18 && e.first >= 10 && e.first <= 12) nu = e.first;
            else { int id = idxHorT3(e); if (id >= 0) others.push_back(id); }
          }
          if (has1014 && nu >= 0 && others.size() == 2) {
            sort(others.begin(), others.end());
            if (others[0] < others[1] && !tblT3_2h0f.count({nu, others[0], others[1]}))
              tblT3_2h0f[{nu, others[0], others[1]}] = {c, repIdx};
          }
        }
      }
    }

    struct T3Item { T3Orb orb; string cs; int nc; };
    vector<T3Item> baseItems, realItems;
    for (auto& o : orbsT3) {
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(41, {{14, 1}, {18, 2}}, o.hor, o.folds, E, br));
      int nc = 0;
      int rt = solveUniversalChartBest(41, E, 22, {{14, 4}, {18, 5}}, 0, 4, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      if (nc == 1) baseItems.push_back({o, cs, nc});
      else realItems.push_back({o, cs, nc});
    }

    map<pair<vector<pair<int, int>>, vector<pair<int, int>>>, string> chunkMap;
    auto emitT3File = [&](const string& modName, const string& prefix, const vector<T3Item>& vec,
                          int maxChunkNodes, int maxChunkItems) {
      string out = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Defs\n"
                   "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                   "/-!\n# Kernel-checked certificates for `MixedHub41` (`b₃ = 0, t = 3`, `" + modName + "`)\n\n"
                   "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                   "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41." + modName + "\n\n"
                   "open Completion TreeChart\n\n"
                   "abbrev T3Spec := List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                   "noncomputable def checkT3Entry (entry : T3Spec × Cert) : Bool :=\n"
                   "  let (hor, folds) := entry.1\n"
                   "  let st := init 41 (TreeChart.E [(14, 1), (18, 2)] hor folds) cl 0 0\n"
                   "  check 41 [] [(14, 4), (18, 5)] entry.2 st.1 st.2.1 st.2.2\n\n";
      int nChunks = 0; size_t pos = 0;
      while (pos < vec.size()) {
        int acc = 0; size_t start = pos;
        while (pos < vec.size() && (pos == start || (acc + vec[pos].nc <= maxChunkNodes && (int)(pos - start) < maxChunkItems))) {
          acc += vec[pos].nc; pos++;
        }
        string cn = prefix + "Chunk" + to_string(nChunks);
        out += "noncomputable def " + cn + " : List (T3Spec × Cert) := [\n";
        for (size_t i = start; i < pos; i++)
          out += "  ((" + pairListLit(vec[i].orb.hor) + ", " + pairListLit(vec[i].orb.folds) + "),\n   " +
                 vec[i].cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
        out += "def " + cn + "Orbits : List T3Spec := [\n";
        for (size_t i = start; i < pos; i++) {
          chunkMap[{vec[i].orb.hor, vec[i].orb.folds}] = modName + "." + cn + "Orbits";
          out += "  (" + pairListLit(vec[i].orb.hor) + ", " + pairListLit(vec[i].orb.folds) + ")" +
                 (i + 1 < pos ? ",\n" : "]\n\n");
        }
        out += "private theorem " + cn + "Orbits_eq : " + cn + "Orbits = " + cn + ".map Prod.fst := rfl\n";
        out += "theorem " + cn + "_ok : " + cn + ".all checkT3Entry = true := by decide +kernel\n\n";
        nChunks++;
      }
      out += "def orbits : List T3Spec :=\n  ";
      for (int k = 0; k < nChunks; k++) out += (k ? " ++ " : "") + prefix + "Chunk" + to_string(k) + "Orbits";
      if (nChunks == 0) out += "[]";
      out += "\n\n";
      out += "private theorem refuted_of_chunk {xs : List (T3Spec × Cert)}\n"
             "    (hok : xs.all checkT3Entry = true) {s : T3Spec} (hs : s ∈ xs.map Prod.fst) :\n"
             "    Refuted 41 [(14, 4), (18, 5)] (init 41 (TreeChart.E [(14, 1), (18, 2)] s.1 s.2) cl 0 0) := by\n"
             "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
             "  have he := List.all_eq_true.mp hok _ hmem\n"
             "  dsimp only [checkT3Entry, init] at he\n"
             "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n"
             "theorem refuted (s : T3Spec) (hs : s ∈ orbits) :\n"
             "    Refuted 41 [(14, 4), (18, 5)] (init 41 (TreeChart.E [(14, 1), (18, 2)] s.1 s.2) cl 0 0) := by\n"
             "  simp only [orbits, List.mem_append] at hs\n";
      string pat = "h0";
      for (int k = 1; k < nChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
      out += "  rcases hs with " + pat + "\n";
      for (int k = 0; k < nChunks; k++)
        out += "  · rw [" + prefix + "Chunk" + to_string(k) + "Orbits_eq] at h" + to_string(k) +
               "; exact refuted_of_chunk " + prefix + "Chunk" + to_string(k) + "_ok h" + to_string(k) + "\n";
      out += "\nend MathProofs.ErdosGyarfas.DiameterFour.MixedHub41." + modName + "\n";
      writeFile(outdir + "/" + modName + ".lean", out);
      return nChunks;
    };

    size_t mid = realItems.size() / 2;
    vector<T3Item> real0(realItems.begin(), realItems.begin() + mid);
    vector<T3Item> real1(realItems.begin() + mid, realItems.end());
    int nChunksBase = emitT3File("CertsT3_Base", "base", baseItems, 1000, 40);
    int nChunks00 = emitT3File("CertsT3_00", "t3a", real0, 3500, 40);
    int nChunks01 = emitT3File("CertsT3_01", "t3b", real1, 3500, 40);

    vector<string> chunkNames; map<string, int> chunkIdOf;
    for (auto& [sp, nm] : chunkMap)
      if (!chunkIdOf.count(nm)) { chunkIdOf[nm] = (int)chunkNames.size(); chunkNames.push_back(nm); }

    string asmOut = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3_Base\n"
                    "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3_00\n"
                    "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3_01\n\n"
                    "/-!\n# Assembly of `MixedHub41` (`b₃ = 0, t = 3`) certificates\n\n"
                    "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                    "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3\n\n"
                    "open Completion TreeChart\n\n"
                    "abbrev T3Spec := List (ℕ × ℕ) × List (ℕ × ℕ)\n\n"
                    "def orbitsT3 : List T3Spec :=\n"
                    "  CertsT3_Base.orbits ++ CertsT3_00.orbits ++ CertsT3_01.orbits\n\n"
                    "def chunkOf (id : ℕ) : List T3Spec :=\n  match id with\n";
    for (size_t k = 0; k < chunkNames.size(); k++)
      asmOut += "  | " + to_string(k) + " => " + chunkNames[k] + "\n";
    asmOut += "  | _ => []\n\n"
              "theorem mem_orbitsT3_of_chunk (id : ℕ) {s : T3Spec} (h : s ∈ chunkOf id) : s ∈ orbitsT3 := by\n"
              "  match id, h with\n";
    auto memAppendChain = [](string expr, int j, int m) -> string {
      if (j > 0) expr = "List.mem_append_right _ (" + expr + ")";
      for (int t = j + 1; t < m; t++) expr = "List.mem_append_left _ (" + expr + ")";
      return expr;
    };
    for (size_t k = 0; k < chunkNames.size(); k++) {
      const string& nm = chunkNames[k];
      int modIdx = 0, m = nChunksBase;
      string pref = "CertsT3_Base.baseChunk";
      if (nm.rfind("CertsT3_00.", 0) == 0) { modIdx = 1; m = nChunks00; pref = "CertsT3_00.t3aChunk"; }
      else if (nm.rfind("CertsT3_01.", 0) == 0) { modIdx = 2; m = nChunks01; pref = "CertsT3_01.t3bChunk"; }
      int j = stoi(nm.substr(pref.size(), nm.size() - pref.size() - string("Orbits").size()));
      string pf = memAppendChain("h", j, m);
      if (modIdx == 0) pf = "List.mem_append_left _ (List.mem_append_left _ (" + pf + "))";
      else if (modIdx == 1) pf = "List.mem_append_left _ (List.mem_append_right _ (" + pf + "))";
      else pf = "List.mem_append_right _ (" + pf + ")";
      asmOut += "  | " + to_string(k) + ", h => exact " + pf + "\n";
    }
    asmOut += "  | _ + " + to_string(chunkNames.size()) + ", h => cases h\n\n"
              "theorem refuted_t3 (s : T3Spec) (hs : s ∈ orbitsT3) :\n"
              "    Refuted 41 [(14, 4), (18, 5)] (init 41 (TreeChart.E [(14, 1), (18, 2)] s.1 s.2) cl 0 0) := by\n"
              "  simp only [orbitsT3, List.mem_append] at hs\n"
              "  rcases hs with (h | h) | h\n"
              "  · exact CertsT3_Base.refuted s h\n"
              "  · exact CertsT3_00.refuted s h\n"
              "  · exact CertsT3_01.refuted s h\n\n"
              "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3\n";
    writeFile(outdir + "/CertsT3.lean", asmOut);
    fprintf(stderr, "U-M41 step7 (b3=0,t=3): %zu total (%zu base + %zu real, %zu chunks), %lld nodes\n",
            orbsT3.size(), baseItems.size(), realItems.size(), chunkNames.size(), sNodes);

    auto cidFor = [&](const T3Orb& o) -> int {
      auto it = chunkMap.find({o.hor, o.folds});
      assert(it != chunkMap.end());
      return chunkIdOf[it->second];
    };

    // NormalizeT3_A.lean (0h4f)
    {
      string na = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3\n\n"
                  "/-!\n# Precomputed orbit normalization table for `MixedHub41` (`b₃ = 0, t = 3`, `0h4f`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_A\n\n"
                  "open RootedTree TreeChart MixedHub43.Defs MixedHub41.Defs CertsT3\n\n";
      map<int, string> mt;
      for (auto& [key, cr] : tblT3_0h4f) {
        auto [u, bi, bj, ci, cj] = key;
        auto& o = orbsT3[cr.second];
        mt[((((u - 10) * 4 + bi) * 4 + bj) * 4 + ci) * 4 + cj] =
            "((" + to_string(cr.first) + ", " + to_string(cidFor(o)) + "), (" +
            pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
      }
      na += "noncomputable def lookupT3_0h4f (u bi bj ci cj : ℕ) : (ℕ × ℕ) × T3Spec :=\n";
      emitTwoLevelMatch(na, "((((u - 10) * 4 + bi) * 4 + bj) * 4 + ci) * 4 + cj", mt, "((0, 0), ([], []))", 64);
      na += "theorem lookupT3_0h4f_ok_chunk : ∀ u ∈ [10, 11, 12], ∀ bi ∈ List.range 4, ∀ bj ∈ List.range 4, bi < bj →\n"
            "    ∀ ci ∈ List.range 4, ∀ cj ∈ List.range 4, ci < cj →\n"
            "    let fs := [foldsB.getD bi (14, 16), foldsB.getD bj (14, 16),\n"
            "               foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)]\n"
            "    hasDisjointFoldsTree fs = false → isFeas [(14, 1), (18, 2)] [(10, 14), (u, 18)] fs = true →\n"
            "    let r := lookupT3_0h4f u bi bj ci cj\n"
            "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
            "    r.2 ∈ chunkOf r.1.2 ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), (u, 18)] = true ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.2 fs = true := by decide +kernel\n\n"
            "theorem lookupT3_0h4f_ok (u bi bj ci cj : ℕ) (hu : u ∈ [10, 11, 12])\n"
            "    (hbi : bi < 4) (hbj : bj < 4) (hbb : bi < bj) (hci : ci < 4) (hcj : cj < 4) (hcc : ci < cj)\n"
            "    (hnd : hasDisjointFoldsTree [foldsB.getD bi (14, 16), foldsB.getD bj (14, 16),\n"
            "      foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)] = false)\n"
            "    (hf : isFeas [(14, 1), (18, 2)] [(10, 14), (u, 18)]\n"
            "      [foldsB.getD bi (14, 16), foldsB.getD bj (14, 16),\n"
            "       foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)] = true) :\n"
            "    let r := lookupT3_0h4f u bi bj ci cj\n"
            "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
            "    r.2 ∈ orbitsT3 ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), (u, 18)] = true ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.2\n"
            "      [foldsB.getD bi (14, 16), foldsB.getD bj (14, 16),\n"
            "       foldsC.getD ci (18, 20), foldsC.getD cj (18, 20)] = true := by\n"
            "  have hsub := lookupT3_0h4f_ok_chunk u hu bi (List.mem_range.mpr hbi) bj (List.mem_range.mpr hbj) hbb\n"
            "    ci (List.mem_range.mpr hci) cj (List.mem_range.mpr hcj) hcc hnd hf\n"
            "  exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, mem_orbitsT3_of_chunk _ hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩\n\n"
            "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_A\n";
      writeFile(outdir + "/NormalizeT3_A.lean", na);
    }

    // NormalizeT3_B.lean (1h2f)
    {
      string nb = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3\n\n"
                  "/-!\n# Precomputed orbit normalization table for `MixedHub41` (`b₃ = 0, t = 3`, `1h2f`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_B\n\n"
                  "open RootedTree TreeChart MixedHub43.Defs MixedHub41.Defs CertsT3\n\n";
      for (int ui = 0; ui < 3; ui++) {
        for (int s = 0; s < 4; s++) {
          int p = ui * 4 + s;
          map<int, string> mt;
          for (auto& [key, cr] : tblT3_1h2f) {
            auto [u, ei, i, j] = key;
            if (u - 10 != ui || ei / 13 != s) continue;
            auto& o = orbsT3[cr.second];
            mt[((ei - s * 13) * 8 + i) * 8 + j] =
                "((" + to_string(cr.first) + ", " + to_string(cidFor(o)) + "), (" +
                pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
          }
          nb += "private noncomputable def lookupT3_1h2f_p" + to_string(p) + " (ei i j : ℕ) : (ℕ × ℕ) × T3Spec :=\n";
          emitTwoLevelMatch(nb, "((ei - " + to_string(s * 13) + ") * 8 + i) * 8 + j", mt, "((0, 0), ([], []))", 64);
        }
      }
      nb += "noncomputable def lookupT3_1h2f (u ei i j : ℕ) : (ℕ × ℕ) × T3Spec :=\n"
            "  match (u - 10) * 4 + ei / 13 with\n";
      for (int p = 0; p < 12; p++)
        nb += "  | " + to_string(p) + " => lookupT3_1h2f_p" + to_string(p) + " ei i j\n";
      nb += "  | _ => ((0, 0), ([], []))\n\n";
      for (int ui = 0; ui < 3; ui++) {
        int u = 10 + ui;
        for (int s = 0; s < 4; s++) {
          int lo = s * 13, hi = min(nH3, (s + 1) * 13);
          nb += "private theorem lookupT3_1h2f_ok_" + to_string(ui) + "_" + to_string(s) +
                " : ∀ ei ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "),\n"
                "    ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, i < j →\n"
                "    let e := allHorT3_41.getD ei (10, 15)\n"
                "    let fs := [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)]\n"
                "    hasDisjointFoldsTree fs = false → isFeas [(14, 1), (18, 2)] [(10, 14), (" + to_string(u) + ", 18), e] fs = true →\n"
                "    let r := lookupT3_1h2f " + to_string(u) + " ei i j\n"
                "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
                "    r.2 ∈ chunkOf r.1.2 ∧\n"
                "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), (" + to_string(u) + ", 18), e] = true ∧\n"
                "    mapsEdgeSet (fullAut r.1.1) r.2.2 fs = true := by decide +kernel\n\n";
        }
      }
      nb += "theorem lookupT3_1h2f_ok (u ei i j : ℕ) (hu : u ∈ [10, 11, 12]) (hei : ei < 52)\n"
            "    (hi : i < 8) (hj : j < 8) (hij : i < j)\n"
            "    (hnd : hasDisjointFoldsTree [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)] = false)\n"
            "    (hf : isFeas [(14, 1), (18, 2)] [(10, 14), (u, 18), allHorT3_41.getD ei (10, 15)]\n"
            "      [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)] = true) :\n"
            "    let r := lookupT3_1h2f u ei i j\n"
            "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
            "    r.2 ∈ orbitsT3 ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), (u, 18), allHorT3_41.getD ei (10, 15)] = true ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.2 [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)] = true := by\n"
            "  have hi' : i ∈ List.range 8 := List.mem_range.mpr hi\n"
            "  have hj' : j ∈ List.range 8 := List.mem_range.mpr hj\n"
            "  have hsub : (lookupT3_1h2f u ei i j).1.1 < 512 ∧ fullAut (lookupT3_1h2f u ei i j).1.1 14 = 14 ∧\n"
            "      fullAut (lookupT3_1h2f u ei i j).1.1 18 = 18 ∧\n"
            "      (lookupT3_1h2f u ei i j).2 ∈ chunkOf (lookupT3_1h2f u ei i j).1.2 ∧\n"
            "      mapsEdgeSet (fullAut (lookupT3_1h2f u ei i j).1.1) (lookupT3_1h2f u ei i j).2.1\n"
            "        [(10, 14), (u, 18), allHorT3_41.getD ei (10, 15)] = true ∧\n"
            "      mapsEdgeSet (fullAut (lookupT3_1h2f u ei i j).1.1) (lookupT3_1h2f u ei i j).2.2\n"
            "        [foldsBC.getD i (14, 16), foldsBC.getD j (14, 16)] = true := by\n"
            "    rcases List.mem_cons.mp hu with rfl | hu\n"
            "    · match hq : ei / 13 with\n"
            "      | 0 => exact lookupT3_1h2f_ok_0_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "      | 1 => exact lookupT3_1h2f_ok_0_1 ei (List.mem_map.mpr ⟨ei - 13, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "      | 2 => exact lookupT3_1h2f_ok_0_2 ei (List.mem_map.mpr ⟨ei - 26, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "      | 3 => exact lookupT3_1h2f_ok_0_3 ei (List.mem_map.mpr ⟨ei - 39, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "      | _ + 4 => omega\n"
            "    · rcases List.mem_cons.mp hu with rfl | hu\n"
            "      · match hq : ei / 13 with\n"
            "        | 0 => exact lookupT3_1h2f_ok_1_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "        | 1 => exact lookupT3_1h2f_ok_1_1 ei (List.mem_map.mpr ⟨ei - 13, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "        | 2 => exact lookupT3_1h2f_ok_1_2 ei (List.mem_map.mpr ⟨ei - 26, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "        | 3 => exact lookupT3_1h2f_ok_1_3 ei (List.mem_map.mpr ⟨ei - 39, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "        | _ + 4 => omega\n"
            "      · rcases List.mem_cons.mp hu with rfl | hu\n"
            "        · match hq : ei / 13 with\n"
            "          | 0 => exact lookupT3_1h2f_ok_2_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "          | 1 => exact lookupT3_1h2f_ok_2_1 ei (List.mem_map.mpr ⟨ei - 13, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "          | 2 => exact lookupT3_1h2f_ok_2_2 ei (List.mem_map.mpr ⟨ei - 26, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "          | 3 => exact lookupT3_1h2f_ok_2_3 ei (List.mem_map.mpr ⟨ei - 39, List.mem_range.mpr (by omega), by omega⟩) i hi' j hj' hij hnd hf\n"
            "          | _ + 4 => omega\n"
            "        · cases hu\n"
            "  exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, mem_orbitsT3_of_chunk _ hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩\n\n"
            "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_B\n";
      writeFile(outdir + "/NormalizeT3_B.lean", nb);
    }

    // NormalizeT3_C.lean (2h0f)
    {
      string nc = "import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.CertsT3\n\n"
                  "/-!\n# Precomputed orbit normalization table for `MixedHub41` (`b₃ = 0, t = 3`, `2h0f`)\n\n"
                  "Generated by `certgen.cpp U-M41`; do not edit by hand.\n-/\n\n"
                  "namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_C\n\n"
                  "open RootedTree TreeChart MixedHub43.Defs MixedHub41.Defs CertsT3\n\n";
      for (int ui = 0; ui < 3; ui++) {
        for (int s = 0; s < 4; s++) {
          int p = ui * 4 + s;
          map<int, string> mt;
          for (auto& [key, cr] : tblT3_2h0f) {
            auto [u, ei, ej] = key;
            if (u - 10 != ui || ei / 13 != s) continue;
            auto& o = orbsT3[cr.second];
            mt[(ei - s * 13) * 64 + ej] =
                "((" + to_string(cr.first) + ", " + to_string(cidFor(o)) + "), (" +
                pairListLit(o.hor) + ", " + pairListLit(o.folds) + "))";
          }
          nc += "private noncomputable def lookupT3_2h0f_p" + to_string(p) + " (ei ej : ℕ) : (ℕ × ℕ) × T3Spec :=\n";
          emitTwoLevelMatch(nc, "(ei - " + to_string(s * 13) + ") * 64 + ej", mt, "((0, 0), ([], []))", 64);
        }
      }
      nc += "noncomputable def lookupT3_2h0f (u ei ej : ℕ) : (ℕ × ℕ) × T3Spec :=\n"
            "  match (u - 10) * 4 + ei / 13 with\n";
      for (int p = 0; p < 12; p++)
        nc += "  | " + to_string(p) + " => lookupT3_2h0f_p" + to_string(p) + " ei ej\n";
      nc += "  | _ => ((0, 0), ([], []))\n\n";
      for (int ui = 0; ui < 3; ui++) {
        int u = 10 + ui;
        for (int s = 0; s < 4; s++) {
          int lo = s * 13, hi = min(nH3, (s + 1) * 13);
          nc += "private theorem lookupT3_2h0f_ok_" + to_string(ui) + "_" + to_string(s) +
                " : ∀ ei ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "),\n"
                "    ∀ ej ∈ List.range 52, ei < ej →\n"
                "    let e₁ := allHorT3_41.getD ei (10, 15); let e₂ := allHorT3_41.getD ej (10, 15)\n"
                "    isFeas [(14, 1), (18, 2)] [(10, 14), (" + to_string(u) + ", 18), e₁, e₂] [] = true →\n"
                "    let r := lookupT3_2h0f " + to_string(u) + " ei ej\n"
                "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
                "    r.2 ∈ chunkOf r.1.2 ∧\n"
                "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), (" + to_string(u) + ", 18), e₁, e₂] = true ∧\n"
                "    r.2.2 = [] := by decide +kernel\n\n";
        }
      }
      nc += "theorem lookupT3_2h0f_ok (u ei ej : ℕ) (hu : u ∈ [10, 11, 12]) (hei : ei < 52) (hej : ej < 52) (hij : ei < ej)\n"
            "    (hf : isFeas [(14, 1), (18, 2)] [(10, 14), (u, 18), allHorT3_41.getD ei (10, 15), allHorT3_41.getD ej (10, 15)] [] = true) :\n"
            "    let r := lookupT3_2h0f u ei ej\n"
            "    r.1.1 < 512 ∧ fullAut r.1.1 14 = 14 ∧ fullAut r.1.1 18 = 18 ∧\n"
            "    r.2 ∈ orbitsT3 ∧\n"
            "    mapsEdgeSet (fullAut r.1.1) r.2.1 [(10, 14), (u, 18), allHorT3_41.getD ei (10, 15), allHorT3_41.getD ej (10, 15)] = true ∧\n"
            "    r.2.2 = [] := by\n"
            "  have hej' : ej ∈ List.range 52 := List.mem_range.mpr hej\n"
            "  have hsub : (lookupT3_2h0f u ei ej).1.1 < 512 ∧ fullAut (lookupT3_2h0f u ei ej).1.1 14 = 14 ∧\n"
            "      fullAut (lookupT3_2h0f u ei ej).1.1 18 = 18 ∧\n"
            "      (lookupT3_2h0f u ei ej).2 ∈ chunkOf (lookupT3_2h0f u ei ej).1.2 ∧\n"
            "      mapsEdgeSet (fullAut (lookupT3_2h0f u ei ej).1.1) (lookupT3_2h0f u ei ej).2.1\n"
            "        [(10, 14), (u, 18), allHorT3_41.getD ei (10, 15), allHorT3_41.getD ej (10, 15)] = true ∧\n"
            "      (lookupT3_2h0f u ei ej).2.2 = [] := by\n"
            "    rcases List.mem_cons.mp hu with rfl | hu\n"
            "    · match hq : ei / 13 with\n"
            "      | 0 => exact lookupT3_2h0f_ok_0_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "      | 1 => exact lookupT3_2h0f_ok_0_1 ei (List.mem_map.mpr ⟨ei - 13, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "      | 2 => exact lookupT3_2h0f_ok_0_2 ei (List.mem_map.mpr ⟨ei - 26, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "      | 3 => exact lookupT3_2h0f_ok_0_3 ei (List.mem_map.mpr ⟨ei - 39, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "      | _ + 4 => omega\n"
            "    · rcases List.mem_cons.mp hu with rfl | hu\n"
            "      · match hq : ei / 13 with\n"
            "        | 0 => exact lookupT3_2h0f_ok_1_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "        | 1 => exact lookupT3_2h0f_ok_1_1 ei (List.mem_map.mpr ⟨ei - 13, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "        | 2 => exact lookupT3_2h0f_ok_1_2 ei (List.mem_map.mpr ⟨ei - 26, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "        | 3 => exact lookupT3_2h0f_ok_1_3 ei (List.mem_map.mpr ⟨ei - 39, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "        | _ + 4 => omega\n"
            "      · rcases List.mem_cons.mp hu with rfl | hu\n"
            "        · match hq : ei / 13 with\n"
            "          | 0 => exact lookupT3_2h0f_ok_2_0 ei (List.mem_map.mpr ⟨ei, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "          | 1 => exact lookupT3_2h0f_ok_2_1 ei (List.mem_map.mpr ⟨ei - 13, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "          | 2 => exact lookupT3_2h0f_ok_2_2 ei (List.mem_map.mpr ⟨ei - 26, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "          | 3 => exact lookupT3_2h0f_ok_2_3 ei (List.mem_map.mpr ⟨ei - 39, List.mem_range.mpr (by omega), by omega⟩) ej hej' hij hf\n"
            "          | _ + 4 => omega\n"
            "        · cases hu\n"
            "  exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, mem_orbitsT3_of_chunk _ hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩\n\n"
            "end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeT3_C\n";
      writeFile(outdir + "/NormalizeT3_C.lean", nc);
    }
  }
  fprintf(stderr, "U-M41 GRAND TOTAL: %lld nodes\n", totalNodes);
}

// Universal solver variant that pre-saturates any open vertex (`>= nClosed`) already at its
// target degree in `E`, wrapping explicit `Cert.sat` nodes at the root so the certificate still
// replays against the standard initial state `init nVerts E (List.range nClosed) 0 0`.
static int solveUniversalChartPreSat(int nVerts, const vector<pair<int, int>>& E, int nClosed,
                                     const vector<pair<int, int>>& baseEx, U ignoreMask,
                                     int maxVar, int& totalNodesOut) {
  N = nVerts; FULL = (N == 64) ? ~0ULL : bit(N) - 1;
  State S0{};
  for (auto [a, b] : E) addE(S0, a, b);
  for (int i = 0; i < nClosed; i++) S0.S |= bit(i);
  for (int i = 0; i < N; i++) delta[i] = 3;
  for (auto [u, dg] : baseEx) delta[u] = dg;

  vector<int> preSat;
  State Ssat = S0;
  for (int i = nClosed; i < N; i++) {
    int dg = pc(S0.P[i]);
    if (dg > delta[i]) { fprintf(stderr, "U-TAdj vertex %d exceeds target deg\n", i); exit(1); }
    if (dg == delta[i]) {
      assert(!(ignoreMask & bit(i)));
      preSat.push_back(i);
      Ssat.S |= bit(i);
    }
  }
  uOpenV.clear();
  for (int i = nClosed; i < N; i++) if (!(Ssat.S & bit(i))) uOpenV.push_back(i);

  pool.clear(); pieces.clear(); holeStates.clear();
  int rt = -1;
  vector<int> bc;
  if (baseCycleU(S0, bc)) {
    rt = mkl(bc.size() == 4 ? CYC4 : CYC8, 0, bc);
  } else {
    int d[64][64];
    for (int s = 0; s < N; s++) {
      fill(d[s], d[s] + N, 99); d[s][s] = 0;
      queue<int> q; q.push(s);
      while (!q.empty()) {
        int x = q.front(); q.pop();
        for (U z = S0.P[x]; z;) { int y = take(z); if (d[s][y] == 99) { d[s][y] = d[s][x] + 1; q.push(y); } }
      }
    }
    vector<pair<pair<int, int>, vector<int>>> unsafe;
    for (size_t a = 0; a < uOpenV.size(); a++)
      for (size_t b = a + 1; b < uOpenV.size(); b++) {
        int u = uOpenV[a], v = uOpenV[b];
        if (Ssat.P[u] & bit(v)) continue;
        vector<int> cyc;
        if (cycleWith(Ssat, u, v, cyc)) unsafe.push_back({{u, v}, cyc});
      }
    State S1 = Ssat;
    for (auto& e : unsafe) addA(S1, e.first.first, e.first.second);
    vector<Clause> baseClauses;
    for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (d[a][b] > 4) {
      int da = 99, db = 99;
      for (int r : uOpenV) { da = min(da, d[a][r]); db = min(db, d[b][r]); }
      if (da + db < 3) continue;
      Clause cl{a, b, {}};
      for (size_t x = 0; x < uOpenV.size(); x++) for (size_t y = x + 1; y < uOpenV.size(); y++) {
        int i = uOpenV[x], j = uOpenV[y];
        if (!(S1.A[i] & bit(j)) && (d[a][i] + d[b][j] <= 3 || d[a][j] + d[b][i] <= 3)) cl.pr.push_back({i, j});
      }
      baseClauses.push_back(cl);
    }
    vector<int> baseOpen = uOpenV;
    vector<Node> bestPool;
    int bestRt = -1, bestNc = 1e9;
    uint64_t rng = 0x123456789abcdefULL;
    for (int v = 0; v < maxVar; v++) {
      uOpenV = baseOpen;
      clauses = baseClauses;
      if (v > 0) {
        for (size_t i = uOpenV.size(); i > 1; i--) {
          rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
          swap(uOpenV[i - 1], uOpenV[(rng >> 33) % i]);
        }
        for (size_t i = clauses.size(); i > 1; i--) {
          rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
          swap(clauses[i - 1], clauses[(rng >> 33) % i]);
        }
      }
      pool.clear(); openLeaf = false;
      int r = solveFastU(S1, ignoreMask);
      if (openLeaf) { fprintf(stderr, "OPEN leaf in U-TAdj solver!\n"); exit(1); }
      for (int k = (int)unsafe.size() - 1; k >= 0; k--) {
        int y = mkl(unsafe[k].second.size() == 4 ? CYC4 : CYC8, 0, unsafe[k].second);
        r = mk(SPLIT, unsafe[k].first.first, unsafe[k].first.second, y, r);
      }
      for (int k = (int)preSat.size() - 1; k >= 0; k--) {
        int u = preSat[k];
        vector<int> nbrs;
        for (U z = S0.P[u]; z;) nbrs.push_back(take(z));
        r = mkl(SAT, u, nbrs, r);
      }
      int nc = nodeCount(r);
      if (nc < bestNc) { bestNc = nc; bestRt = r; bestPool = pool; }
      if (bestNc <= 2000) break;
    }
    pool = move(bestPool);
    rt = bestRt;
  }
  totalNodesOut = nodeCount(rt);
  if (!replay(rt, S0)) { fprintf(stderr, "U-TAdj replay failed\n"); exit(1); }
  for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(rt, i)) {
    fprintf(stderr, "U-TAdj cert mentions ignored vertex %d\n", i); exit(1);
  }
  cut(rt, S0);
  for (auto& p : pieces) holeStates.push_back(p.second);
  for (size_t k = 0; k < pieces.size(); k++) {
    if (!replay(pieces[k].first, pieces[k].second)) { fprintf(stderr, "U-TAdj piece %zu replay failed\n", k); exit(1); }
    for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(pieces[k].first, i)) {
      fprintf(stderr, "U-TAdj piece %zu mentions ignored vertex %d\n", k, i); exit(1);
    }
  }
  if (!replay(rt, S0)) { fprintf(stderr, "U-TAdj post-cut root replay failed\n"); exit(1); }
  return rt;
}

static void runUTAdj(const string& outdir) {
  auto writeFile = [&](const string& fname, const string& body) {
    FILE* f = fopen(fname.c_str(), "w");
    if (!f) { perror(fname.c_str()); exit(1); }
    fputs(body.c_str(), f);
    fclose(f);
  };
  long long totalNodes = 0;

  // ==================== 1. Certs42.lean ====================
  // Two missing adjacent-hub t=2 (3h0f) charts at order 42: hor = [(10, 18), (14, hb), (18, hb)]
  // for hb in {19, 20}.
  {
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.TreeChart\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for adjacent degree-four hubs at order `42`\n\n"
                 "Generated by `certgen.cpp U-TAdj`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs42\n\n"
                 "open Completion TreeChart\n\n";
    long long sNodes = 0;
    for (int hb : {19, 20}) {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(42, {{18, 1}, {hb, 1}}, {{10, 18}, {14, hb}, {18, hb}}, {}, E, br);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChartPreSat(42, E, 22, {{18, 4}, {hb, 4}}, 0ULL, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string tag = "ref_42_" + to_string(hb);
      string initExpr = "(init 42 (TreeChart.E [(18, 1), (" + to_string(hb) +
                        ", 1)] [(10, 18), (14, " + to_string(hb) + "), (18, " + to_string(hb) +
                        ")] []) cl 0 0)";
      emitConcreteTwoHub(out, tag, 42, 18, 4, hb, 4, initExpr, rt);
    }
    out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs42\n";
    writeFile(outdir + "/Certs42.lean", out);
    fprintf(stderr, "U-TAdj 42: 2 certs, %lld nodes\n", sNodes);
  }

  // ==================== 2. Certs44.lean ====================
  // Universal hub-independent order-44 Chart A (`t = 0`, `hor = [(10, 14)]`, `folds = []`).
  // Works for ALL pairs `p, q in allRim 44`, adjacent or nonadjacent!
  {
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.TreeChart\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked universal certificate for adjacent degree-four hubs at order `44`\n\n"
                 "Generated by `certgen.cpp U-TAdj`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs44\n\n"
                 "open Completion TreeChart\n\n";
    vector<pair<int, int>> E; vector<int> br;
    bool ok = buildTreeChart(44, {}, {{10, 14}}, {}, E, br);
    assert(ok);
    U ignAll = 0; for (int v = 22; v < 44; v++) ignAll |= bit(v);
    int nc = 0;
    int rt = solveUniversalChartPreSat(44, E, 22, {}, ignAll, 16, nc);
    assert(pieces.empty());
    totalNodes += nc;
    emitTwoHubUniversal(out, "ref_44_t0", 44, 4, 4,
                        "(init 44 (TreeChart.E [] [(10, 14)] []) cl 0 0)", "(allRim 44)", 0, 0, rt);
    out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs44\n";
    writeFile(outdir + "/Certs44.lean", out);
    fprintf(stderr, "U-TAdj 44: 1 universal cert, %d nodes\n", nc);
  }

  // ==================== 3. Certs46.lean ====================
  // Order 46 adjacent degree-four hubs:
  //   1a. Different branches of `c₁`: 1 cert (`ref_46_diff`)
  //   1b. Same branch of `c₁`: 13 direct certs (`refuted_same_direct`) + 40 split certs (`refuted_same_ext`)
  //   2.  Different cones `ch ≠ ck` fork: 1 (`s₂ = 24`) + 12 (`s₂ ∈ {25, 27, 28, 38}`, `w ∈ {34, 35, 36}`)
  {
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.TreeChart\n"
                 "import MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n"
                 "/-!\n# Kernel-checked certificates for adjacent degree-four hubs at order `46`\n\n"
                 "Generated by `certgen.cpp U-TAdj`; do not edit by hand.\n-/\n\n"
                 "namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs46\n\n"
                 "open Completion TreeChart\n\n";
    long long sNodes = 0;

    // 1a. Different branches of `c₁`
    {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(46, {{10, 1}, {14, 1}}, {{10, 14}}, {}, E, br);
      assert(ok);
      int nc = 0;
      int rt = solveUniversalChartPreSat(46, E, 22, {{10, 4}, {14, 4}}, 0ULL, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      emitConcreteTwoHub(out, "ref_46_diff", 46, 10, 4, 14, 4,
                         "(init 46 (TreeChart.E [(10, 1), (14, 1)] [(10, 14)] []) cl 0 0)", rt);
    }

    // Helper definition shared by 1b direct and 1b extended
    out += "def extraSameBase (k w₁ w₂ : ℕ) : List (ℕ × ℕ) :=\n"
           "  let ck0 := if k = 11 then 24 else 26\n"
           "  let ck1 := if k = 11 then 25 else 27\n"
           "  [(22, 30), (23, 34), (ck0, w₁), (ck1, w₂)]\n\n";

    // 1b direct (13 tuples) and 1b extended (40 tuples)
    set<tuple<int, int, int>> splitSet = {
      {11, 32, 36}, {12, 31, 35}, {12, 31, 36}, {12, 32, 35}, {12, 32, 36}
    };
    struct DirectItem { int k, w1, w2; string cs; int nc; };
    vector<DirectItem> directItems;
    for (int k : {11, 12}) for (int w1 : {30, 31, 32}) for (int w2 : {34, 35, 36}) {
      if (splitSet.count({k, w1, w2})) continue;
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(46, {{10, 1}, {k, 1}}, {{10, k}}, {}, E, br);
      assert(ok);
      int ck0 = (k == 11) ? 24 : 26, ck1 = (k == 11) ? 25 : 27;
      E.push_back({22, 30}); E.push_back({23, 34});
      E.push_back({ck0, w1}); E.push_back({ck1, w2});
      int nc = 0;
      int rt = solveUniversalChartPreSat(46, E, 22, {{10, 4}, {k, 4}}, 0ULL, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      directItems.push_back({k, w1, w2, cs, nc});
    }

    out += "abbrev DirectSpec := ℕ × ℕ × ℕ\n\n"
           "noncomputable def checkDirectEntry (entry : DirectSpec × Cert) : Bool :=\n"
           "  let (k, w₁, w₂) := entry.1\n"
           "  let st := init 46 (TreeChart.E [(10, 1), (k, 1)] [(10, k)] [] ++ extraSameBase k w₁ w₂) cl 0 0\n"
           "  check 46 [] [(10, 4), (k, 4)] entry.2 st.1 st.2.1 st.2.2\n\n"
           "noncomputable def directChunk : List (DirectSpec × Cert) := [\n";
    for (size_t i = 0; i < directItems.size(); i++) {
      auto& it = directItems[i];
      out += "  ((" + to_string(it.k) + ", " + to_string(it.w1) + ", " + to_string(it.w2) + "),\n   " +
             it.cs + ")" + (i + 1 < directItems.size() ? ",\n" : "]\n\n");
    }
    out += "def directSameSpecs : List DirectSpec := [\n";
    for (size_t i = 0; i < directItems.size(); i++) {
      auto& it = directItems[i];
      out += "  (" + to_string(it.k) + ", " + to_string(it.w1) + ", " + to_string(it.w2) + ")" +
             (i + 1 < directItems.size() ? ",\n" : "]\n\n");
    }
    out += "private theorem directSameSpecs_eq : directSameSpecs = directChunk.map Prod.fst := rfl\n"
           "theorem directChunk_ok : directChunk.all checkDirectEntry = true := by decide +kernel\n\n"
           "theorem refuted_same_direct (k w₁ w₂ : ℕ) (h : (k, w₁, w₂) ∈ directSameSpecs) :\n"
           "    Refuted 46 [(10, 4), (k, 4)]\n"
           "      (init 46 (TreeChart.E [(10, 1), (k, 1)] [(10, k)] [] ++ extraSameBase k w₁ w₂) cl 0 0) := by\n"
           "  rw [directSameSpecs_eq] at h\n"
           "  obtain ⟨⟨s', c⟩, hmem, heq⟩ := List.mem_map.mp h\n"
           "  subst heq\n"
           "  have he := List.all_eq_true.mp directChunk_ok _ hmem\n"
           "  dsimp only [checkDirectEntry, init] at he\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n";

    // 1b extended (5 * 8 = 40 tuples), chunked into <= 3000 nodes per chunk
    struct ExtItem { int k, w1, w2, v; string cs; int nc; };
    vector<ExtItem> extItems;
    for (auto [k, w1, w2] : splitSet) {
      int ck0 = (k == 11) ? 24 : 26, ck1 = (k == 11) ? 25 : 27;
      for (int v : {23, 24, 25, 26, 27, 28, 29, 38}) {
        vector<pair<int, int>> E; vector<int> br;
        bool ok = buildTreeChart(46, {{10, 1}, {k, 1}}, {{10, k}}, {}, E, br);
        assert(ok);
        E.push_back({22, 30}); E.push_back({23, 34});
        E.push_back({ck0, w1}); E.push_back({ck1, w2});
        E.push_back({22, v});
        int nc = 0;
        int rt = solveUniversalChartPreSat(46, E, 22, {{10, 4}, {k, 4}}, 0ULL, 8, nc);
        assert(pieces.empty());
        sNodes += nc; totalNodes += nc;
        string cs; emitTerm(cs, rt);
        extItems.push_back({k, w1, w2, v, cs, nc});
      }
    }

    out += "abbrev ExtSpec := ℕ × ℕ × ℕ × ℕ\n\n"
           "noncomputable def checkExtEntry (entry : ExtSpec × Cert) : Bool :=\n"
           "  let (k, w₁, w₂, v) := entry.1\n"
           "  let st := init 46 (TreeChart.E [(10, 1), (k, 1)] [(10, k)] [] ++ extraSameBase k w₁ w₂ ++ [(22, v)]) cl 0 0\n"
           "  check 46 [] [(10, 4), (k, 4)] entry.2 st.1 st.2.1 st.2.2\n\n";
    int nExtChunks = 0;
    size_t pos = 0;
    while (pos < extItems.size()) {
      int acc = 0; size_t start = pos;
      while (pos < extItems.size() && (pos == start || (acc + extItems[pos].nc <= 3000 && pos - start < 20))) {
        acc += extItems[pos].nc; pos++;
      }
      string cn = "extChunk" + to_string(nExtChunks);
      out += "noncomputable def " + cn + " : List (ExtSpec × Cert) := [\n";
      for (size_t i = start; i < pos; i++) {
        auto& it = extItems[i];
        out += "  ((" + to_string(it.k) + ", " + to_string(it.w1) + ", " + to_string(it.w2) + ", " +
               to_string(it.v) + "),\n   " + it.cs + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
      }
      out += "def " + cn + "Specs : List ExtSpec := [\n";
      for (size_t i = start; i < pos; i++) {
        auto& it = extItems[i];
        out += "  (" + to_string(it.k) + ", " + to_string(it.w1) + ", " + to_string(it.w2) + ", " +
               to_string(it.v) + ")" + (i + 1 < pos ? ",\n" : "]\n\n");
      }
      out += "private theorem " + cn + "Specs_eq : " + cn + "Specs = " + cn + ".map Prod.fst := rfl\n";
      out += "theorem " + cn + "_ok : " + cn + ".all checkExtEntry = true := by decide +kernel\n\n";
      nExtChunks++;
    }
    out += "def extSameSpecs : List ExtSpec :=\n  ";
    for (int k = 0; k < nExtChunks; k++) out += (k ? " ++ " : "") + string("extChunk") + to_string(k) + "Specs";
    out += "\n\n";
    out += "private theorem refuted_ext_of_chunk {xs : List (ExtSpec × Cert)}\n"
           "    (hok : xs.all checkExtEntry = true) {s : ExtSpec} (hs : s ∈ xs.map Prod.fst) :\n"
           "    Refuted 46 [(10, 4), (s.1, 4)]\n"
           "      (init 46 (TreeChart.E [(10, 1), (s.1, 1)] [(10, s.1)] [] ++ extraSameBase s.1 s.2.1 s.2.2.1 ++ [(22, s.2.2.2)]) cl 0 0) := by\n"
           "  obtain ⟨⟨s', c⟩, hmem, rfl⟩ := List.mem_map.mp hs\n"
           "  have he := List.all_eq_true.mp hok _ hmem\n"
           "  dsimp only [checkExtEntry, init] at he\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n";
    out += "theorem refuted_same_ext (k w₁ w₂ v : ℕ) (h : (k, w₁, w₂, v) ∈ extSameSpecs) :\n"
           "    Refuted 46 [(10, 4), (k, 4)]\n"
           "      (init 46 (TreeChart.E [(10, 1), (k, 1)] [(10, k)] [] ++ extraSameBase k w₁ w₂ ++ [(22, v)]) cl 0 0) := by\n"
           "  simp only [extSameSpecs, List.mem_append] at h\n";
    string pat = "h0";
    for (int k = 1; k < nExtChunks; k++) pat = "(" + pat + " | h" + to_string(k) + ")";
    out += "  rcases h with " + pat + "\n";
    for (int k = 0; k < nExtChunks; k++)
      out += "  · rw [extChunk" + to_string(k) + "Specs_eq] at h" + to_string(k) +
             "; exact refuted_ext_of_chunk extChunk" + to_string(k) + "_ok h" + to_string(k) + "\n";
    out += "\n";

    // 2. Different cones `ch ≠ ck` fork
    // 2a. `s₂ = 24`
    {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(46, {{10, 1}}, {}, {{10, 12}}, E, br);
      assert(ok);
      E.push_back({22, 30}); E.push_back({23, 31}); E.push_back({24, 34}); E.push_back({22, 24});
      int nc = 0;
      int rt = solveUniversalChartPreSat(46, E, 22, {{10, 4}, {22, 4}}, 0ULL, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      emitConcreteTwoHub(out, "ref_46_fork_24", 46, 10, 4, 22, 4,
                         "(init 46 (TreeChart.E [(10, 1)] [] [(10, 12)] ++ [(22, 30), (23, 31), (24, 34), (22, 24)]) cl 0 0)", rt);
    }
    // 2b. `s₂ ∈ {25, 27, 28, 38}`, `w ∈ {34, 35, 36}` (12 tuples)
    struct ForkItem { int s2, w; string cs; int nc; };
    vector<ForkItem> forkItems;
    for (int s2 : {25, 27, 28, 38}) for (int w : {34, 35, 36}) {
      vector<pair<int, int>> E; vector<int> br;
      bool ok = buildTreeChart(46, {{10, 1}}, {}, {{10, 12}}, E, br);
      assert(ok);
      E.push_back({22, 30}); E.push_back({23, 31}); E.push_back({24, 34});
      E.push_back({22, s2}); E.push_back({s2, w});
      int nc = 0;
      int rt = solveUniversalChartPreSat(46, E, 22, {{10, 4}, {22, 4}}, 0ULL, 8, nc);
      assert(pieces.empty());
      sNodes += nc; totalNodes += nc;
      string cs; emitTerm(cs, rt);
      forkItems.push_back({s2, w, cs, nc});
    }
    out += "abbrev ForkSpec := ℕ × ℕ\n\n"
           "noncomputable def checkForkEntry (entry : ForkSpec × Cert) : Bool :=\n"
           "  let (s₂, w) := entry.1\n"
           "  let st := init 46 (TreeChart.E [(10, 1)] [] [(10, 12)] ++ [(22, 30), (23, 31), (24, 34), (22, s₂), (s₂, w)]) cl 0 0\n"
           "  check 46 [] [(10, 4), (22, 4)] entry.2 st.1 st.2.1 st.2.2\n\n"
           "noncomputable def forkChunk : List (ForkSpec × Cert) := [\n";
    for (size_t i = 0; i < forkItems.size(); i++) {
      auto& it = forkItems[i];
      out += "  ((" + to_string(it.s2) + ", " + to_string(it.w) + "),\n   " + it.cs + ")" +
             (i + 1 < forkItems.size() ? ",\n" : "]\n\n");
    }
    out += "def forkExtSpecs : List ForkSpec := [\n";
    for (size_t i = 0; i < forkItems.size(); i++) {
      auto& it = forkItems[i];
      out += "  (" + to_string(it.s2) + ", " + to_string(it.w) + ")" +
             (i + 1 < forkItems.size() ? ",\n" : "]\n\n");
    }
    out += "private theorem forkExtSpecs_eq : forkExtSpecs = forkChunk.map Prod.fst := rfl\n"
           "theorem forkChunk_ok : forkChunk.all checkForkEntry = true := by decide +kernel\n\n"
           "theorem refuted_fork_ext (s₂ w : ℕ) (h : (s₂, w) ∈ forkExtSpecs) :\n"
           "    Refuted 46 [(10, 4), (22, 4)]\n"
           "      (init 46 (TreeChart.E [(10, 1)] [] [(10, 12)] ++ [(22, 30), (23, 31), (24, 34), (22, s₂), (s₂, w)]) cl 0 0) := by\n"
           "  rw [forkExtSpecs_eq] at h\n"
           "  obtain ⟨⟨s', c⟩, hmem, heq⟩ := List.mem_map.mp h\n"
           "  subst heq\n"
           "  have he := List.all_eq_true.mp forkChunk_ok _ hmem\n"
           "  dsimp only [checkForkEntry, init] at he\n"
           "  exact check_sound (R := []) refuted_nil c _ _ _ he\n\n";

    out += "end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs46\n";
    writeFile(outdir + "/Certs46.lean", out);
    fprintf(stderr, "U-TAdj 46: 1 diff + 13 direct + 40 ext (%d chunks) + 13 fork, %lld nodes\n",
            nExtChunks, sNodes);
  }
  fprintf(stderr, "U-TAdj GRAND TOTAL: %lld nodes\n", totalNodes);
}

// ---------------------------------------------------------------- U-DD15 (Royle n <= 15, diameter-free)
static bool hasFarNode(int id) {
  const Node& nd = pool[id];
  if (nd.t == FAR) return true;
  if (nd.t == SPLIT) return hasFarNode(nd.y) || hasFarNode(nd.z);
  if (nd.t == SAT) return hasFarNode(nd.y);
  return false;
}

static void computeCycDeadDD(const State& s, U cycDead[64]) {
  memset(cycDead, 0, 64 * sizeof(U));
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    U cand = poss(s, u) & ~s.P[u];
    for (U z = cand; z;) {
      int v = take(z);
      if (v <= u) continue;
      vector<int> cyc;
      if (cycleWith(s, u, v, cyc)) { cycDead[u] |= bit(v); cycDead[v] |= bit(u); }
    }
  }
}

static int lazyDegLeafDD(const State& s, int u, U cycDeadU) {
  U needWrap = (poss(s, u) & ~s.P[u]) & cycDeadU;
  vector<pair<int, vector<int>>> steps;
  State cur = s;
  for (U z = needWrap; z;) {
    int v = take(z);
    vector<int> cyc;
    if (!cycleWith(cur, u, v, cyc)) { fprintf(stderr, "lazyDegLeafDD: no cyc (%d,%d)\n", u, v); exit(1); }
    steps.push_back({v, cyc});
    addA(cur, u, v);
  }
  int tail = degLeaf(cur, u);
  for (int k = (int)steps.size() - 1; k >= 0; k--) {
    int v = steps[k].first;
    auto& cyc = steps[k].second;
    int y = mkl(cyc.size() == 4 ? CYC4 : CYC8, 0, cyc);
    tail = mk(SPLIT, u, v, y, tail);
  }
  return tail;
}

static int tryQuickFailDD(const State& s, int u, int v) {
  vector<int> cyc;
  if (cycleWith(s, u, v, cyc)) return mkl(cyc.size() == 4 ? CYC4 : CYC8, 0, cyc);
  State ty = s; addE(ty, u, v);
  vector<int> sv;
  for (int w : {u, v})
    if (pc(ty.P[w]) == delta[w] && !(ty.S & bit(w))) { ty.S |= bit(w); sv.push_back(w); }
  int failU = -1, bestWrap = 1000;
  U failMask = 0;
  for (int x = 0; x < N; x++) {
    if (ty.S & bit(x)) continue;
    int need = delta[x] - pc(ty.P[x]);
    U c = poss(ty, x) & ~ty.P[x];
    if (pc(c) < need) { failU = x; failMask = 0; bestWrap = 0; break; }
    if (pc(c) <= need + 5) {
      U cd = 0; int live = 0;
      for (U z = c; z;) {
        int y = take(z);
        vector<int> c2;
        if (cycleWith(ty, x, y, c2)) cd |= bit(y);
        else live++;
      }
      if (live < need && pc(cd) < bestWrap) { failU = x; failMask = cd; bestWrap = pc(cd); }
    }
  }
  if (failU < 0) return -1;
  int leaf = lazyDegLeafDD(ty, failU, failMask);
  for (int k = (int)sv.size() - 1; k >= 0; k--) {
    int w = sv[k]; vector<int> nb; for (U z = ty.P[w]; z;) nb.push_back(take(z));
    leaf = mkl(SAT, w, nb, leaf);
  }
  return leaf;
}

static int solveLazyDD(State s);

static int forceEdgeLazyDD(const State& s, int u, int v, int noLeaf) {
  vector<int> cyc; int y;
  State t = s; addE(t, u, v);
  if (cycleWith(s, u, v, cyc)) y = mkl(cyc.size() == 4 ? CYC4 : CYC8, 0, cyc);
  else {
    vector<int> sv;
    for (int w : {u, v})
      if (pc(t.P[w]) == delta[w] && !(t.S & bit(w))) { t.S |= bit(w); sv.push_back(w); }
    y = solveLazyDD(t);
    for (int k = (int)sv.size() - 1; k >= 0; k--) {
      int w = sv[k]; vector<int> nb; for (U z = t.P[w]; z;) nb.push_back(take(z));
      y = mkl(SAT, w, nb, y);
    }
  }
  return mk(SPLIT, u, v, y, noLeaf);
}

static int wrapQuickDeadDD(const State& s, const vector<pair<int, int>>& quickDead,
                           function<int(const State&)> cont) {
  vector<tuple<State, int, int>> steps;
  State cur = s;
  for (auto [a, b] : quickDead) {
    if ((cur.P[a] & bit(b)) || (cur.A[a] & bit(b)) || (cur.S & bit(a)) || (cur.S & bit(b))) continue;
    steps.push_back({cur, a, b});
    addA(cur, a, b);
  }
  int tail = cont(cur);
  for (int k = (int)steps.size() - 1; k >= 0; k--) {
    auto& [st, a, b] = steps[k];
    int y = tryQuickFailDD(st, a, b);
    if (y < 0) { fprintf(stderr, "wrapQuickDeadDD fail\n"); exit(1); }
    tail = mk(SPLIT, a, b, y, tail);
  }
  return tail;
}

static int solveLazyDD(State s) {
  U cycDead[64];
  computeCycDeadDD(s, cycDead);
  int bestFailU = -1, bestFailW = 1000;
  int bestForceU = -1, bestForceW = 1000, bestForceV = -1;
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    int need = delta[u] - pc(s.P[u]);
    U c = poss(s, u) & ~s.P[u];
    U d = c & cycDead[u];
    U live = c & ~d;
    int kl = pc(live);
    if (kl < need) {
      if (pc(d) < bestFailW) { bestFailW = pc(d); bestFailU = u; }
    } else if (kl == need) {
      if (pc(d) < bestForceW) {
        bestForceW = pc(d); bestForceU = u;
        int bv = -1, bvc = 1000;
        for (U z = live; z;) {
          int v = take(z);
          int vc = pc(poss(s, v) & ~s.P[v] & ~cycDead[v]);
          if (vc < bvc) { bvc = vc; bv = v; }
        }
        bestForceV = bv;
      }
    }
  }
  if (bestFailU >= 0) return lazyDegLeafDD(s, bestFailU, cycDead[bestFailU]);
  if (bestForceU >= 0) {
    State tn = s; addA(tn, bestForceU, bestForceV);
    return forceEdgeLazyDD(s, bestForceU, bestForceV, lazyDegLeafDD(tn, bestForceU, cycDead[bestForceU]));
  }
  U qDead[64] = {};
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    U live = poss(s, u) & ~s.P[u] & ~cycDead[u];
    for (U z = live; z;) {
      int v = take(z);
      if (v <= u) continue;
      size_t mark = pool.size();
      int q = tryQuickFailDD(s, u, v);
      pool.resize(mark);
      if (q >= 0) { qDead[u] |= bit(v); qDead[v] |= bit(u); }
    }
  }
  int bestU = -1, bestBr = 1000, bestNeed = -1, bestDead = 1000;
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    int need = delta[u] - pc(s.P[u]);
    U c = poss(s, u) & ~s.P[u];
    U d = c & (cycDead[u] | qDead[u]);
    U live = c & ~d;
    int kl = pc(live);
    if (kl < need) {
      vector<pair<int, int>> qd; for (U z = d; z;) qd.push_back({u, take(z)});
      return wrapQuickDeadDD(s, qd, [&](const State& st) { return degLeaf(st, u); });
    }
    if (kl == need) {
      vector<pair<int, int>> qd; for (U z = d; z;) qd.push_back({u, take(z)});
      int bv = __builtin_ctzll(live);
      State tn = s; addA(tn, u, bv);
      int noLeaf = wrapQuickDeadDD(tn, qd, [&](const State& st) { return degLeaf(st, u); });
      return forceEdgeLazyDD(s, u, bv, noLeaf);
    }
    int br = kl - need + 1;
    int nd = pc(d);
    if (br < bestBr || (br == bestBr && need > bestNeed) || (br == bestBr && need == bestNeed && nd < bestDead)) {
      bestBr = br; bestNeed = need; bestDead = nd; bestU = u;
    }
  }
  if (bestU < 0) { openLeaf = true; return 0; }
  int need = delta[bestU] - pc(s.P[bestU]);
  U c = poss(s, bestU) & ~s.P[bestU];
  U d = c & (cycDead[bestU] | qDead[bestU]);
  vector<pair<int, int>> cands, qd;
  for (U z = d; z;) qd.push_back({bestU, take(z)});
  for (U z = c & ~d; z;) cands.push_back({bestU, take(z)});
  sort(cands.begin(), cands.end(), [&](auto a, auto b) {
    int va = a.second, vb = b.second;
    int ca = pc(poss(s, va) & ~s.P[va] & ~(cycDead[va] | qDead[va])) - (delta[va] - pc(s.P[va]));
    int cb = pc(poss(s, vb) & ~s.P[vb] & ~(cycDead[vb] | qDead[vb])) - (delta[vb] - pc(s.P[vb]));
    if (ca != cb) return ca < cb;
    return va < vb;
  });
  int kTake = (int)cands.size() - need + 1;
  cands.resize(kTake);
  vector<State> states; State cur = s;
  for (auto [i, j] : cands) { states.push_back(cur); addA(cur, i, j); }
  int tail = wrapQuickDeadDD(cur, qd, [&](const State& st) { return degLeaf(st, bestU); });
  for (int k = (int)cands.size() - 1; k >= 0; k--)
    tail = forceEdgeLazyDD(states[k], cands[k].first, cands[k].second, tail);
  return tail;
}

static int solveDDCase(int nVerts, const vector<pair<int, int>>& ex,
                       const vector<pair<int, int>>& E, const vector<pair<int, int>>& NonE,
                       int& totalNodesOut) {
  N = nVerts; FULL = (N == 64) ? ~0ULL : bit(N) - 1;
  for (int i = 0; i < N; i++) delta[i] = 3;
  for (auto [u, dg] : ex) delta[u] = dg;
  State S0{};
  for (auto [a, b] : E) addE(S0, a, b);
  for (auto [a, b] : NonE) addA(S0, a, b);
  pool.clear(); pieces.clear(); holeStates.clear();
  int rt = -1;
  vector<int> bc;
  if (baseCycleU(S0, bc)) {
    rt = mkl(bc.size() == 4 ? CYC4 : CYC8, 0, bc);
  } else {
    State S1 = S0;
    vector<int> initSat;
    for (int u = 0; u < N; u++)
      if (pc(S1.P[u]) == delta[u]) { S1.S |= bit(u); initSat.push_back(u); }
    openLeaf = false;
    rt = solveLazyDD(S1);
    if (openLeaf) { fprintf(stderr, "OPEN leaf in solveDDCase n=%d!\n", nVerts); exit(1); }
    for (int k = (int)initSat.size() - 1; k >= 0; k--) {
      int w = initSat[k]; vector<int> nb; for (U z = S1.P[w]; z;) nb.push_back(take(z));
      rt = mkl(SAT, w, nb, rt);
    }
  }
  totalNodesOut = nodeCount(rt);
  if (hasFarNode(rt)) { fprintf(stderr, "FAR node in solveDDCase!\n"); exit(1); }
  if (!replay(rt, S0)) { fprintf(stderr, "DD pre-cut replay failed!\n"); exit(1); }
  cut(rt, S0);
  for (auto& p : pieces) holeStates.push_back(p.second);
  for (size_t k = 0; k < pieces.size(); k++) {
    if (hasFarNode(pieces[k].first)) { fprintf(stderr, "FAR node in DD piece %zu!\n", k); exit(1); }
    if (!replay(pieces[k].first, pieces[k].second)) { fprintf(stderr, "DD piece %zu replay failed!\n", k); exit(1); }
  }
  if (hasFarNode(rt) || !replay(rt, S0)) { fprintf(stderr, "DD post-cut replay failed!\n"); exit(1); }
  return rt;
}

static void emitDDBlock(string& out, const string& tag, int nVerts, const string& exExpr,
                        const string& initExpr, int rt) {
  int np = (int)pieces.size();
  auto rList = [&](int k) {
    string t = "[";
    for (int j = 0; j < k; j++) { if (j) t += ", "; t += stateLit(pieces[j].second); }
    return t + "]";
  };
  for (int k = 0; k < np; k++) {
    string pcStr; emitTerm(pcStr, pieces[k].first);
    string hr = "refutedNoDiam_nil";
    for (int j = k - 1; j >= 0; j--) hr = "(refutedNoDiam_cons " + tag + "_p" + to_string(j) + " " + hr + ")";
    out += "private noncomputable def " + tag + "_c" + to_string(k) + " : Cert :=\n  " + pcStr + "\n\n";
    out += "private theorem " + tag + "_p" + to_string(k) + " : RefutedNoDiam " + to_string(nVerts) + " " + exExpr +
           "\n    " + stateLit(pieces[k].second) + " :=\n"
           "  check_sound_no_diam (R := " + rList(k) + ") " + hr + " " + tag + "_c" + to_string(k) +
           " _ _ _ (by decide +kernel) (by decide +kernel)\n\n";
  }
  string rtStr; emitTerm(rtStr, rt);
  string hr = "refutedNoDiam_nil";
  for (int j = np - 1; j >= 0; j--) hr = "(refutedNoDiam_cons " + tag + "_p" + to_string(j) + " " + hr + ")";
  out += "private noncomputable def " + tag + "_c : Cert :=\n  " + rtStr + "\n\n";
  out += "theorem " + tag + " : RefutedNoDiam " + to_string(nVerts) + " " + exExpr + " " + initExpr + " :=\n"
         "  check_sound_no_diam (R := " + rList(np) + ") " + hr + " " + tag + "_c _ _ _ (by decide +kernel) (by decide +kernel)\n\n";
}

static void runUDD15(const string& outdir) {
  struct DDCase {
    int kind; // 0, 1, 2, 3
    string tag;
    string specTuple;
    int n;
    vector<pair<int, int>> ex, E, NonE;
    string exExpr, initExpr;
  };
  vector<DDCase> all;
  for (int n = 10; n <= 15; n++) {
    int maxH = (n == 15) ? 3 : (n / 3 - 1);
    for (int h = 0; h <= maxH; h++) {
      if (h == 0) {
        if (n % 2 == 1) continue;
        for (int t = 0; t <= 1; t++) {
          DDCase c; c.kind = 0; c.n = n;
          c.tag = "h0_" + to_string(n) + "_" + to_string(t);
          c.specTuple = "(" + to_string(n) + ", " + to_string(t) + ")";
          c.exExpr = "[]";
          c.initExpr = "(ddInit " + to_string(n) + " (ddEdgesH0 " + to_string(t) + ") [])";
          c.E = {{0, 1}, {0, 2}, {0, 3}};
          if (t == 0) c.E.insert(c.E.end(), {{1, 4}, {1, 5}, {2, 6}, {2, 7}, {3, 8}, {3, 9}});
          else c.E.insert(c.E.end(), {{1, 2}, {1, 4}, {2, 5}, {3, 6}, {3, 7}});
          all.push_back(c);
        }
      } else if (h == 1) {
        for (int D = 4; 1 + 2 * D <= n; D++) {
          if ((3 * (n - 1) + D) % 2 != 0) continue;
          if (D % 2 == 1 && 2 + 2 * D > n) continue;
          for (int t = 0; 2 * t <= D; t++) {
            if (1 + 3 * D - 2 * t > n) continue;
            DDCase c; c.kind = 1; c.n = n;
            c.tag = "h1_" + to_string(n) + "_" + to_string(D) + "_" + to_string(t);
            c.specTuple = "(" + to_string(n) + ", " + to_string(D) + ", " + to_string(t) + ")";
            c.ex = {{0, D}};
            c.exExpr = "[(0, " + to_string(D) + ")]";
            c.initExpr = "(ddInit " + to_string(n) + " (ddEdgesH1 " + to_string(D) + " " + to_string(t) + ") [])";
            for (int i = 1; i <= D; i++) c.E.push_back({0, i});
            for (int i = 0; i < t; i++) c.E.push_back({2 * i + 1, 2 * i + 2});
            int cur = D + 1;
            for (int i = 1; i <= 2 * t; i++) c.E.push_back({i, cur++});
            for (int i = 2 * t + 1; i <= D; i++) { c.E.push_back({i, cur++}); c.E.push_back({i, cur++}); }
            all.push_back(c);
          }
        }
      } else if (h == 2) {
        for (int D0 = 4; 1 + 2 * D0 <= n; D0++) {
          if (D0 % 2 == 1 && 2 + 2 * D0 > n) continue;
          for (int D1 = 4; D1 <= D0; D1++) {
            if (D1 % 2 == 1 && 2 + 2 * D1 > n) continue;
            if ((3 * (n - 2) + D0 + D1) % 2 != 0) continue;
            for (int cc = 0; cc <= 1; cc++) {
              if (2 + D0 + D1 - cc > n) continue;
              for (int m2 = 0; m2 <= cc; m2++) {
                int rem0 = D0 - (cc == 1 ? (m2 ? 2 : 1) : 0);
                int base0 = 2 + (cc == 1 ? (m2 ? 2 : 1) : 0);
                for (int t0 = 0; 2 * t0 <= rem0; t0++) {
                  if (1 + 3 * D0 - 2 * (t0 + m2) > n) continue;
                  int rem1 = D1 - cc;
                  int base1 = 2 + D0;
                  for (int m21 = 0; m21 <= ((cc == 1 && m2 == 0) ? 1 : 0); m21++) {
                    for (int t1 = 0; 2 * t1 <= rem1 - m21; t1++) {
                      if (1 + 3 * D1 - 2 * (t1 + m21) > n) continue;
                      if (D0 == D1) {
                        if (cc == 0 && t0 < t1) continue;
                        if (cc == 1 && m21 == 1) continue;
                        if (cc == 1 && m2 == 0 && m21 == 0 && t0 < t1) continue;
                      }
                      DDCase c; c.kind = 2; c.n = n;
                      c.tag = "h2_" + to_string(n) + "_" + to_string(D0) + "_" + to_string(D1) + "_" +
                              to_string(cc) + "_" + to_string(m2) + "_" + to_string(t0) + "_" +
                              to_string(m21) + "_" + to_string(t1);
                      c.specTuple = "(" + to_string(n) + ", " + to_string(D0) + ", " + to_string(D1) + ", " +
                                    to_string(cc) + ", " + to_string(m2) + ", " + to_string(t0) + ", " +
                                    to_string(m21) + ", " + to_string(t1) + ")";
                      c.ex = {{0, D0}, {1, D1}};
                      c.exExpr = "[(0, " + to_string(D0) + "), (1, " + to_string(D1) + ")]";
                      string args = to_string(D0) + " " + to_string(D1) + " " + to_string(cc) + " " +
                                    to_string(m2) + " " + to_string(t0) + " " + to_string(m21) + " " + to_string(t1);
                      c.initExpr = "(ddInit " + to_string(n) + " (ddEdgesH2 " + args + ") (ddNonEdgesH2 " + args + "))";
                      for (int i = 0; i < D0; i++) c.E.push_back({0, 2 + i});
                      if (cc == 1) c.E.push_back({1, 2});
                      for (int i = 0; i < rem1; i++) c.E.push_back({1, base1 + i});
                      set<pair<int, int>> m0edges, m1edges;
                      if (m2) { c.E.push_back({2, 3}); m0edges.insert({2, 3}); }
                      for (int k = 0; k < t0; k++) { c.E.push_back({base0 + 2 * k, base0 + 2 * k + 1}); m0edges.insert({base0 + 2 * k, base0 + 2 * k + 1}); }
                      for (int a = 2; a < 2 + D0; a++) for (int b = a + 1; b < 2 + D0; b++)
                        if (!m0edges.count({a, b})) c.NonE.push_back({a, b});
                      int b1start = base1;
                      if (m21) { c.E.push_back({2, base1}); m1edges.insert({2, base1}); b1start++; }
                      for (int k = 0; k < t1; k++) { c.E.push_back({b1start + 2 * k, b1start + 2 * k + 1}); m1edges.insert({b1start + 2 * k, b1start + 2 * k + 1}); }
                      vector<int> n1v; if (cc == 1) n1v.push_back(2);
                      for (int i = 0; i < rem1; i++) n1v.push_back(base1 + i);
                      for (size_t i = 0; i < n1v.size(); i++) for (size_t j = i + 1; j < n1v.size(); j++)
                        if (!m1edges.count({n1v[i], n1v[j]})) c.NonE.push_back({n1v[i], n1v[j]});
                      all.push_back(c);
                    }
                  }
                }
              }
            }
          }
        }
      } else if (h == 3) {
        for (int eM = 0; eM <= 3; eM++) {
          vector<pair<int, int>> mE;
          if (eM >= 1) mE.push_back({0, 1});
          if (eM >= 2) mE.push_back({0, 2});
          if (eM >= 3) mE.push_back({1, 2});
          for (int D0 = 4; 1 + 2 * D0 <= n; D0++) {
            if (D0 % 2 == 1 && 2 + 2 * D0 > n) continue;
            for (int D1 = 4; 1 + 2 * D1 <= n; D1++) {
              if (D1 % 2 == 1 && 2 + 2 * D1 > n) continue;
              for (int D2 = 4; 1 + 2 * D2 <= n; D2++) {
                if (D2 % 2 == 1 && 2 + 2 * D2 > n) continue;
                if (D0 + D1 + D2 > n - 3 + eM) continue;
                if ((3 * (n - 3) + D0 + D1 + D2) % 2 != 0) continue;
                if (eM == 0 && !(D0 >= D1 && D1 >= D2)) continue;
                if (eM == 1 && !(D0 >= D1)) continue;
                if (eM == 2 && !(D1 >= D2)) continue;
                if (eM == 3 && !(D0 >= D1 && D1 >= D2)) continue;
                DDCase c; c.kind = 3; c.n = n;
                c.tag = "h3_" + to_string(n) + "_" + to_string(eM) + "_" + to_string(D0) + "_" +
                        to_string(D1) + "_" + to_string(D2);
                c.specTuple = "(" + to_string(n) + ", " + to_string(eM) + ", " + to_string(D0) + ", " +
                              to_string(D1) + ", " + to_string(D2) + ")";
                c.ex = {{0, D0}, {1, D1}, {2, D2}};
                c.exExpr = "[(0, " + to_string(D0) + "), (1, " + to_string(D1) + "), (2, " + to_string(D2) + ")]";
                c.initExpr = "(ddInit " + to_string(n) + " (ddEdgesH3 " + to_string(eM) + " " +
                             to_string(D0) + " " + to_string(D1) + " " + to_string(D2) + ") [])";
                int D[3] = {D0, D1, D2};
                int cur = 3, dcur[3] = {};
                for (auto [a, b] : mE) {
                  int v = cur++; c.E.push_back({a, v}); c.E.push_back({b, v});
                  dcur[a]++; dcur[b]++;
                }
                for (int a = 0; a < 3; a++)
                  for (int k = dcur[a]; k < D[a]; k++) c.E.push_back({a, cur++});
                all.push_back(c);
              }
            }
          }
        }
      }
    }
  }

  int fileNo = 0;
  long long grandNodes = 0;
  int curFileNodes = 0;
  string curBody;
  auto flushFile = [&]() {
    if (curBody.empty()) return;
    char fn[512], mod[64];
    snprintf(mod, sizeof mod, "Certs%02d", fileNo);
    snprintf(fn, sizeof fn, "%s/%s.lean", outdir.c_str(), mod);
    string out =
      "import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15.Defs\n\n"
      "/-!\n# Diameter-free refutation certificates for Royle `n ≤ 15`, shard " + string(mod) + "\n\n"
      "Generated by `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (`U-DD15`);\n"
      "do not edit by hand. Every certificate is `.far`-free and kernel-checked via `check_sound_no_diam`.\n-/\n\n"
      "namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15\n\n"
      "open MathProofs.ErdosGyarfas.DiameterFour.Completion\n"
      "open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru\n\n";
    out += curBody;
    out += "end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15\n";
    writeFile(fn, out);
    fprintf(stderr, "U-DD15 %s: %d nodes\n", mod, curFileNodes);
    curBody.clear(); curFileNodes = 0; fileNo++;
  };

  vector<pair<string, string>> lists[4]; // (specTuple, tag)
  for (auto& c : all) {
    int nc = 0;
    int rt = solveDDCase(c.n, c.ex, c.E, c.NonE, nc);
    if (curFileNodes > 0 && curFileNodes + nc > 55000) flushFile();
    emitDDBlock(curBody, c.tag, c.n, c.exExpr, c.initExpr, rt);
    curFileNodes += nc;
    grandNodes += nc;
    lists[c.kind].push_back({c.specTuple, c.tag});
    if (curFileNodes >= 45000) flushFile();
  }
  flushFile();

  // Emit All.lean assembly module
  string out;
  for (int k = 0; k < fileNo; k++) {
    char buf[128];
    snprintf(buf, sizeof buf, "import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15.Certs%02d\n", k);
    out += buf;
  }
  out += "\n/-!\n# Assembly of all diameter-free refutation certificates for Royle `n ≤ 15`\n\n"
         "Generated by `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (`U-DD15`);\n"
         "do not edit by hand.\n-/\n\n"
         "namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15\n\n"
         "open MathProofs.ErdosGyarfas.DiameterFour.Completion\n"
         "open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru\n\n";

  auto emitDispatch = [&](int kind, const string& listName, const string& typeStr,
                          const string& thmName, const string& binders, const string& tupExpr,
                          const string& goalExpr, const string& rflPat) {
    out += "def " + listName + " : List (" + typeStr + ") := [\n";
    for (size_t i = 0; i < lists[kind].size(); i++)
      out += "  " + lists[kind][i].first + (i + 1 < lists[kind].size() ? ",\n" : "]\n\n");
    string simpExtra = (rflPat == "rfl") ? "" : ", Prod.mk.injEq";
    out += "theorem " + thmName + " " + binders + " (h : " + tupExpr + " ∈ " + listName + ") :\n"
           "    " + goalExpr + " := by\n"
           "  simp only [" + listName + ", List.mem_cons, List.not_mem_nil, or_false" + simpExtra + "] at h\n"
           "  rcases h with ";
    for (size_t i = 0; i < lists[kind].size(); i++) {
      if (i) out += " | ";
      out += rflPat;
    }
    out += "\n  exacts [";
    for (size_t i = 0; i < lists[kind].size(); i++) {
      if (i) out += (i % 4 == 0 ? ",\n    " : ", ");
      out += lists[kind][i].second;
    }
    out += "]\n\n";
  };

  emitDispatch(0, "specsH0", "ℕ × ℕ", "refuted_h0", "(n t : ℕ)", "(n, t)",
               "RefutedNoDiam n [] (ddInit n (ddEdgesH0 t) [])", "⟨rfl, rfl⟩");
  emitDispatch(1, "specsH1", "ℕ × ℕ × ℕ", "refuted_h1", "(n D t : ℕ)", "(n, D, t)",
               "RefutedNoDiam n [(0, D)] (ddInit n (ddEdgesH1 D t) [])", "⟨rfl, rfl, rfl⟩");
  emitDispatch(2, "specsH2", "ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ", "refuted_h2",
               "(n D0 D1 c m2 t0 m21 t1 : ℕ)", "(n, D0, D1, c, m2, t0, m21, t1)",
               "RefutedNoDiam n [(0, D0), (1, D1)] (ddInit n (ddEdgesH2 D0 D1 c m2 t0 m21 t1) (ddNonEdgesH2 D0 D1 c m2 t0 m21 t1))",
               "⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩");
  emitDispatch(3, "specsH3", "ℕ × ℕ × ℕ × ℕ × ℕ", "refuted_h3", "(n eM D0 D1 D2 : ℕ)",
               "(n, eM, D0, D1, D2)",
               "RefutedNoDiam n [(0, D0), (1, D1), (2, D2)] (ddInit n (ddEdgesH3 eM D0 D1 D2) [])",
               "⟨rfl, rfl, rfl, rfl, rfl⟩");

  out += "end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15\n";
  writeFile(outdir + "/All.lean", out);
  fprintf(stderr, "U-DD15 GRAND TOTAL: %zu cases (%zu h0, %zu h1, %zu h2, %zu h3), %lld nodes, %d files\n",
          all.size(), lists[0].size(), lists[1].size(), lists[2].size(), lists[3].size(), grandNodes, fileNo);
}

// ---------------------------------------------------------------- U-DD17 (Markstrom n in {16, 17}, {C4, C8, C16}-free)

static void enumPathMasks16(const State& s, int cur, int rem, U used,
                            vector<pair<int, U>>& out) {
  if (rem == 0) { out.push_back({cur, used}); return; }
  for (U nxt = s.P[cur] & ~used; nxt;) {
    int w = take(nxt);
    enumPathMasks16(s, w, rem - 1, used | bit(w), out);
  }
}

static bool findPathInMask16(const State& s, int cur, int dst, int rem, U avail,
                             vector<int>& out) {
  if (rem == 0) return cur == dst;
  if (rem == 1) {
    if ((s.P[cur] & bit(dst)) && (avail & bit(dst))) { out.push_back(dst); return true; }
    return false;
  }
  for (U nxt = s.P[cur] & avail & ~bit(dst); nxt;) {
    int w = take(nxt);
    out.push_back(w);
    if (findPathInMask16(s, w, dst, rem - 1, avail & ~bit(w), out)) return true;
    out.pop_back();
  }
  return false;
}

static bool path15With(const State& s, int u, int v, vector<int>& cyc) {
  if (N < 16) return false;
  int totalE = 0;
  for (int i = 0; i < N; i++) totalE += pc(s.P[i]);
  if (totalE < 30) return false;
  if (N == 16) {
    for (int i = 0; i < 16; i++) {
      int d = pc(s.P[i]);
      if (i == u || i == v) { if (d < 1) return false; }
      else { if (d < 2) return false; }
    }
  }
  vector<pair<int, U>> L, R;
  enumPathMasks16(s, u, 7, bit(u) | bit(v), L);
  if (L.empty()) return false;
  enumPathMasks16(s, v, 8, bit(u) | bit(v), R);
  if (R.empty()) return false;
  vector<U> Rb[20];
  for (auto [endv, mask] : R) Rb[endv].push_back(mask);
  for (auto [endv, maskL] : L) {
    U innerL = maskL ^ bit(u) ^ bit(v);
    for (U maskR : Rb[endv]) {
      U innerR = maskR ^ bit(endv) ^ bit(u) ^ bit(v);
      if ((innerL & innerR) == 0) {
        vector<int> pL{u}, pR{v};
        if (!findPathInMask16(s, u, endv, 7, maskL ^ bit(u) ^ bit(v), pL)) continue;
        if (!findPathInMask16(s, v, endv, 8, maskR ^ bit(u) ^ bit(v), pR)) continue;
        cyc = pL;
        for (int k = (int)pR.size() - 2; k >= 0; k--) cyc.push_back(pR[k]);
        if (cyc.size() == 16) return true;
      }
    }
  }
  return false;
}

static bool cycleWith16(const State& s, int u, int v, vector<int>& cyc) {
  if (cycleWith(s, u, v, cyc)) return true;
  if (path15With(s, u, v, cyc)) return true;
  return false;
}

static int mkCycNode16(const vector<int>& cyc) {
  if (cyc.size() == 4) return mkl(CYC4, 0, cyc);
  if (cyc.size() == 8) return mkl(CYC8, 0, cyc);
  if (cyc.size() == 16) return mkl(CYC16, 0, cyc);
  fprintf(stderr, "mkCycNode16: unexpected len %zu\n", cyc.size());
  exit(1);
}

static bool baseCycleDD16(const State& s, vector<int>& cyc) {
  if (baseCycleU(s, cyc)) return true;
  for (int a = 0; a < N; a++)
    for (U z = s.P[a]; z;) {
      int b = take(z);
      if (b <= a) continue;
      State t = s; t.P[a] &= ~bit(b); t.P[b] &= ~bit(a);
      if (path15With(t, a, b, cyc)) return true;
    }
  return false;
}

static void computeCycDeadDD16(const State& s, U cycDead[64]) {
  memset(cycDead, 0, 64 * sizeof(U));
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    U cand = poss(s, u) & ~s.P[u];
    for (U z = cand; z;) {
      int v = take(z);
      if (v <= u) continue;
      vector<int> cyc;
      if (cycleWith16(s, u, v, cyc)) { cycDead[u] |= bit(v); cycDead[v] |= bit(u); }
    }
  }
}

static int lazyDegLeafDD16(const State& s, int u, U cycDeadU) {
  U needWrap = (poss(s, u) & ~s.P[u]) & cycDeadU;
  vector<pair<int, vector<int>>> steps;
  State cur = s;
  for (U z = needWrap; z;) {
    int v = take(z);
    vector<int> cyc;
    if (!cycleWith16(cur, u, v, cyc)) { fprintf(stderr, "lazyDegLeafDD16: no cyc (%d,%d)\n", u, v); exit(1); }
    steps.push_back({v, cyc});
    addA(cur, u, v);
  }
  int tail = degLeaf(cur, u);
  for (int k = (int)steps.size() - 1; k >= 0; k--) {
    int v = steps[k].first;
    int y = mkCycNode16(steps[k].second);
    tail = mk(SPLIT, u, v, y, tail);
  }
  return tail;
}

static int tryQuickFailDD16(const State& s, int u, int v) {
  vector<int> cyc;
  if (cycleWith16(s, u, v, cyc)) return mkCycNode16(cyc);
  State ty = s; addE(ty, u, v);
  vector<int> sv;
  for (int w : {u, v})
    if (pc(ty.P[w]) == delta[w] && !(ty.S & bit(w))) { ty.S |= bit(w); sv.push_back(w); }
  int failU = -1, bestWrap = 1000;
  U failMask = 0;
  for (int x = 0; x < N; x++) {
    if (ty.S & bit(x)) continue;
    int need = delta[x] - pc(ty.P[x]);
    U c = poss(ty, x) & ~ty.P[x];
    if (pc(c) < need) { failU = x; failMask = 0; bestWrap = 0; break; }
    if (pc(c) <= need + 4) {
      U cd = 0; int live = 0;
      for (U z = c; z;) {
        int y = take(z);
        vector<int> c2;
        if (cycleWith16(ty, x, y, c2)) cd |= bit(y);
        else live++;
      }
      if (live < need && pc(cd) < bestWrap) { failU = x; failMask = cd; bestWrap = pc(cd); }
    }
  }
  if (failU < 0) return -1;
  int leaf = lazyDegLeafDD16(ty, failU, failMask);
  for (int k = (int)sv.size() - 1; k >= 0; k--) {
    int w = sv[k]; vector<int> nb; for (U z = ty.P[w]; z;) nb.push_back(take(z));
    leaf = mkl(SAT, w, nb, leaf);
  }
  return leaf;
}

static int solveLazyDD16(State s);

static int forceEdgeLazyDD16(const State& s, int u, int v, int noLeaf) {
  vector<int> cyc; int y;
  State t = s; addE(t, u, v);
  if (cycleWith16(s, u, v, cyc)) y = mkCycNode16(cyc);
  else {
    vector<int> sv;
    for (int w : {u, v})
      if (pc(t.P[w]) == delta[w] && !(t.S & bit(w))) { t.S |= bit(w); sv.push_back(w); }
    y = solveLazyDD16(t);
    for (int k = (int)sv.size() - 1; k >= 0; k--) {
      int w = sv[k]; vector<int> nb; for (U z = t.P[w]; z;) nb.push_back(take(z));
      y = mkl(SAT, w, nb, y);
    }
  }
  return mk(SPLIT, u, v, y, noLeaf);
}

static int wrapQuickDeadDD16(const State& s, const vector<pair<int, int>>& quickDead,
                             function<int(const State&)> cont) {
  vector<tuple<State, int, int>> steps;
  State cur = s;
  for (auto [a, b] : quickDead) {
    if ((cur.P[a] & bit(b)) || (cur.A[a] & bit(b)) || (cur.S & bit(a)) || (cur.S & bit(b))) continue;
    steps.push_back({cur, a, b});
    addA(cur, a, b);
  }
  int tail = cont(cur);
  for (int k = (int)steps.size() - 1; k >= 0; k--) {
    auto& [st, a, b] = steps[k];
    int y = tryQuickFailDD16(st, a, b);
    if (y < 0) { fprintf(stderr, "wrapQuickDeadDD16 fail\n"); exit(1); }
    tail = mk(SPLIT, a, b, y, tail);
  }
  return tail;
}

static int solveLazyDD16(State s) {
  U cycDead[64];
  computeCycDeadDD16(s, cycDead);
  int bestFailU = -1, bestFailW = 1000;
  int bestForceU = -1, bestForceW = 1000, bestForceV = -1;
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    int need = delta[u] - pc(s.P[u]);
    U c = poss(s, u) & ~s.P[u];
    U d = c & cycDead[u];
    U live = c & ~d;
    int kl = pc(live);
    if (kl < need) {
      if (pc(d) < bestFailW) { bestFailW = pc(d); bestFailU = u; }
    } else if (kl == need) {
      if (pc(d) < bestForceW) {
        bestForceW = pc(d); bestForceU = u;
        int bv = -1, bvc = 1000;
        for (U z = live; z;) {
          int v = take(z);
          int vc = pc(poss(s, v) & ~s.P[v] & ~cycDead[v]);
          if (vc < bvc) { bvc = vc; bv = v; }
        }
        bestForceV = bv;
      }
    }
  }
  if (bestFailU >= 0) return lazyDegLeafDD16(s, bestFailU, cycDead[bestFailU]);
  if (bestForceU >= 0) {
    State tn = s; addA(tn, bestForceU, bestForceV);
    return forceEdgeLazyDD16(s, bestForceU, bestForceV, lazyDegLeafDD16(tn, bestForceU, cycDead[bestForceU]));
  }
  U qDead[64] = {};
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    U live = poss(s, u) & ~s.P[u] & ~cycDead[u];
    for (U z = live; z;) {
      int v = take(z);
      if (v <= u) continue;
      size_t mark = pool.size();
      int q = tryQuickFailDD16(s, u, v);
      pool.resize(mark);
      if (q >= 0) { qDead[u] |= bit(v); qDead[v] |= bit(u); }
    }
  }
  int bestU = -1, bestBr = 1000, bestNeed = -1, bestDead = 1000;
  for (int u = 0; u < N; u++) {
    if (s.S & bit(u)) continue;
    int need = delta[u] - pc(s.P[u]);
    U c = poss(s, u) & ~s.P[u];
    U d = c & (cycDead[u] | qDead[u]);
    U live = c & ~d;
    int kl = pc(live);
    if (kl < need) {
      vector<pair<int, int>> qd; for (U z = d; z;) qd.push_back({u, take(z)});
      return wrapQuickDeadDD16(s, qd, [&](const State& st) { return degLeaf(st, u); });
    }
    if (kl == need) {
      vector<pair<int, int>> qd; for (U z = d; z;) qd.push_back({u, take(z)});
      int bv = __builtin_ctzll(live);
      State tn = s; addA(tn, u, bv);
      int noLeaf = wrapQuickDeadDD16(tn, qd, [&](const State& st) { return degLeaf(st, u); });
      return forceEdgeLazyDD16(s, u, bv, noLeaf);
    }
    int br = kl - need + 1;
    int nd = pc(d);
    if (br < bestBr || (br == bestBr && need > bestNeed) || (br == bestBr && need == bestNeed && nd < bestDead)) {
      bestBr = br; bestNeed = need; bestDead = nd; bestU = u;
    }
  }
  if (bestU < 0) { openLeaf = true; return 0; }
  int need = delta[bestU] - pc(s.P[bestU]);
  U c = poss(s, bestU) & ~s.P[bestU];
  U d = c & (cycDead[bestU] | qDead[bestU]);
  vector<pair<int, int>> cands, qd;
  for (U z = d; z;) qd.push_back({bestU, take(z)});
  for (U z = c & ~d; z;) cands.push_back({bestU, take(z)});
  sort(cands.begin(), cands.end(), [&](auto a, auto b) {
    int va = a.second, vb = b.second;
    int ca = pc(poss(s, va) & ~s.P[va] & ~(cycDead[va] | qDead[va])) - (delta[va] - pc(s.P[va]));
    int cb = pc(poss(s, vb) & ~s.P[vb] & ~(cycDead[vb] | qDead[vb])) - (delta[vb] - pc(s.P[vb]));
    if (ca != cb) return ca < cb;
    return va < vb;
  });
  int kTake = (int)cands.size() - need + 1;
  cands.resize(kTake);
  vector<State> states; State cur = s;
  for (auto [i, j] : cands) { states.push_back(cur); addA(cur, i, j); }
  int tail = wrapQuickDeadDD16(cur, qd, [&](const State& st) { return degLeaf(st, bestU); });
  for (int k = (int)cands.size() - 1; k >= 0; k--)
    tail = forceEdgeLazyDD16(states[k], cands[k].first, cands[k].second, tail);
  return tail;
}

static int solveDD16Case(int nVerts, const vector<pair<int, int>>& ex,
                         const vector<pair<int, int>>& E, const vector<pair<int, int>>& NonE,
                         int& totalNodesOut) {
  N = nVerts; FULL = (N == 64) ? ~0ULL : bit(N) - 1;
  for (int i = 0; i < N; i++) delta[i] = 3;
  for (auto [u, dg] : ex) delta[u] = dg;
  State S0{};
  for (auto [a, b] : E) addE(S0, a, b);
  for (auto [a, b] : NonE) addA(S0, a, b);
  pool.clear(); pieces.clear(); holeStates.clear();
  int rt = -1;
  vector<int> bc;
  if (baseCycleDD16(S0, bc)) {
    rt = mkCycNode16(bc);
  } else {
    State S1 = S0;
    vector<int> initSat;
    for (int u = 0; u < N; u++)
      if (pc(S1.P[u]) == delta[u]) { S1.S |= bit(u); initSat.push_back(u); }
    openLeaf = false;
    rt = solveLazyDD16(S1);
    if (openLeaf) { fprintf(stderr, "OPEN leaf in solveDD16Case n=%d!\n", nVerts); exit(1); }
    for (int k = (int)initSat.size() - 1; k >= 0; k--) {
      int w = initSat[k]; vector<int> nb; for (U z = S1.P[w]; z;) nb.push_back(take(z));
      rt = mkl(SAT, w, nb, rt);
    }
  }
  totalNodesOut = nodeCount(rt);
  if (hasFarNode(rt)) { fprintf(stderr, "FAR node in solveDD16Case!\n"); exit(1); }
  if (!replay(rt, S0)) { fprintf(stderr, "DD16 pre-cut replay failed!\n"); exit(1); }
  cut(rt, S0);
  for (auto& p : pieces) holeStates.push_back(p.second);
  for (size_t k = 0; k < pieces.size(); k++) {
    if (hasFarNode(pieces[k].first)) { fprintf(stderr, "FAR node in DD16 piece %zu!\n", k); exit(1); }
    if (!replay(pieces[k].first, pieces[k].second)) { fprintf(stderr, "DD16 piece %zu replay failed!\n", k); exit(1); }
  }
  if (hasFarNode(rt) || !replay(rt, S0)) { fprintf(stderr, "DD16 post-cut replay failed!\n"); exit(1); }
  return rt;
}

static void runUDD17(const string& outdir) {
  struct M17Case {
    int kind; // 0, 1, 2, 3, 4
    string tag;
    string specTuple;
    int n;
    vector<pair<int, int>> ex, E, NonE;
    string exExpr, initExpr;
  };
  auto buildH1Edges = [](int D, int t) {
    vector<pair<int, int>> E;
    for (int i = 1; i <= D; i++) E.push_back({0, i});
    for (int i = 0; i < t; i++) E.push_back({2 * i + 1, 2 * i + 2});
    int cur = D + 1;
    for (int i = 1; i <= 2 * t; i++) E.push_back({i, cur++});
    for (int i = 2 * t + 1; i <= D; i++) { E.push_back({i, cur++}); E.push_back({i, cur++}); }
    return E;
  };
  vector<M17Case> all;

  // h = 0 (n = 16 only; n = 17 is odd)
  {
    vector<pair<int, int>> eT1{{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,6},{3,7}};
    vector<pair<int, int>> eT0{{0,1},{0,2},{0,3},{1,4},{1,5},{2,6},{2,7},{3,8},{3,9}};
    vector<pair<int, int>> nonTF{{1,2},{1,3},{2,3},{4,5},{6,7},{8,9}};
    vector<pair<vector<pair<int,int>>, vector<pair<int,int>>>> h0Specs = {
      {eT1, {}}, {eT1, {}}, {eT0, nonTF}, {eT0, nonTF}, {eT0, nonTF}, {eT0, nonTF}, {eT0, nonTF}
    };
    vector<vector<pair<int,int>>> extras = {
      {{4,6},{4,8}}, {{4,8},{4,9}},
      {{4,6},{4,8}}, {{4,6},{4,10}},
      {{4,10},{4,11},{5,6},{5,8}}, {{4,10},{4,11},{5,6},{5,12}}, {{4,10},{4,11},{5,12},{5,13}}
    };
    for (int c = 0; c < 7; c++) {
      M17Case m; m.kind = 0; m.n = 16;
      m.tag = "h0_16_" + to_string(c);
      m.specTuple = to_string(c);
      m.exExpr = "[]";
      m.initExpr = "(ddInit 16 (m17EdgesH0 " + to_string(c) + ") (m17NonEdgesH0 " + to_string(c) + "))";
      m.E = h0Specs[c].first;
      m.E.insert(m.E.end(), extras[c].begin(), extras[c].end());
      m.NonE = h0Specs[c].second;
      all.push_back(m);
    }
  }

  // h = 1 (n = 16 and n = 17)
  for (int n : {16, 17}) {
    for (int D = 4; 1 + 2 * D <= n; D++) {
      if ((3 * (n - 1) + D) % 2 != 0) continue;
      if (D % 2 == 1 && 2 + 2 * D > n) continue;
      for (int t = 0; 2 * t <= D; t++) {
        if (1 + 3 * D - 2 * t > n) continue;
        vector<pair<int, vector<pair<int, int>>>> subs;
        if (n == 17 && D == 4) {
          if (t == 0) subs = {{1,{{5,6},{5,7}}},{2,{{5,6},{5,13}}},{3,{{5,7},{5,9}}},{4,{{5,7},{5,13}}},{5,{{5,13},{5,14}}}};
          else if (t == 1) subs = {{1,{{5,7},{5,9}}},{2,{{5,7},{5,11}}},{3,{{5,11},{5,12}}}};
          else if (t == 2) subs = {{1,{{5,7},{5,8},{6,7},{6,9}}},{2,{{5,7},{5,8},{6,9},{6,10}}},{3,{{5,7},{5,9}}},{4,{{5,9},{5,10}}}};
        } else {
          subs = {{0, {}}};
        }
        for (auto& [sub, ext] : subs) {
          M17Case m; m.kind = 1; m.n = n;
          m.tag = "h1_" + to_string(n) + "_" + to_string(D) + "_" + to_string(t) + "_" + to_string(sub);
          m.specTuple = "(" + to_string(n) + ", " + to_string(D) + ", " + to_string(t) + ", " + to_string(sub) + ")";
          m.ex = {{0, D}};
          m.exExpr = "[(0, " + to_string(D) + ")]";
          m.initExpr = "(ddInit " + to_string(n) + " (m17EdgesH1 " + to_string(D) + " " + to_string(t) + " " + to_string(sub) + ") [])";
          m.E = buildH1Edges(D, t);
          m.E.insert(m.E.end(), ext.begin(), ext.end());
          all.push_back(m);
        }
      }
    }
  }

  // h = 2 (B2(0)-anchored, n = 16 and n = 17)
  for (int n : {16, 17}) {
    for (int D0 = 4; 1 + 2 * D0 <= n; D0++) {
      if (D0 % 2 == 1 && 2 + 2 * D0 > n) continue;
      for (int D1 = 4; D1 <= D0; D1++) {
        if (D1 % 2 == 1 && 2 + 2 * D1 > n) continue;
        if ((3 * (n - 2) + D0 + D1) % 2 != 0) continue;
        for (int t0 = 0; 2 * t0 <= D0; t0++) {
          int b2 = 1 + 3 * D0 - 2 * t0;
          if (b2 > n) continue;
          for (int mode = 0; mode <= 2; mode++) {
            int u1 = -1;
            if (mode == 0) { if (b2 >= n) continue; u1 = b2; }
            else if (mode == 1) { if (t0 == 0) continue; u1 = D0 + 1; }
            else if (mode == 2) { if (2 * t0 == D0) continue; u1 = D0 + 2 * t0 + 1; }
            M17Case m; m.kind = 2; m.n = n;
            m.tag = "h2_" + to_string(n) + "_" + to_string(D0) + "_" + to_string(D1) + "_" + to_string(t0) + "_" + to_string(mode);
            m.specTuple = "(" + to_string(n) + ", " + to_string(D0) + ", " + to_string(D1) + ", " + to_string(t0) + ", " + to_string(mode) + ")";
            m.ex = {{0, D0}, {u1, D1}};
            m.exExpr = "[(0, " + to_string(D0) + "), (m17High2 " + to_string(D0) + " " + to_string(t0) + " " + to_string(mode) + ", " + to_string(D1) + ")]";
            m.initExpr = "(ddInit " + to_string(n) + " (ddEdgesH1 " + to_string(D0) + " " + to_string(t0) + ") [])";
            m.E = buildH1Edges(D0, t0);
            all.push_back(m);
          }
        }
      }
    }
  }

  // h = 3 (M-anchored, n = 16 and n = 17, with N(0) matching split for (17, 0, 4, 4, 4))
  for (int n : {16, 17}) {
    for (int eM = 0; eM <= 3; eM++) {
      vector<pair<int, int>> mE;
      if (eM >= 1) mE.push_back({0, 1});
      if (eM >= 2) mE.push_back({0, 2});
      if (eM >= 3) mE.push_back({1, 2});
      for (int D0 = 4; 1 + 2 * D0 <= n; D0++) {
        if (D0 % 2 == 1 && 2 + 2 * D0 > n) continue;
        for (int D1 = 4; 1 + 2 * D1 <= n; D1++) {
          if (D1 % 2 == 1 && 2 + 2 * D1 > n) continue;
          for (int D2 = 4; 1 + 2 * D2 <= n; D2++) {
            if (D2 % 2 == 1 && 2 + 2 * D2 > n) continue;
            if (D0 + D1 + D2 > n - 3 + eM) continue;
            if ((3 * (n - 3) + D0 + D1 + D2) % 2 != 0) continue;
            if (eM == 0 && !(D0 >= D1 && D1 >= D2)) continue;
            if (eM == 1 && !(D0 >= D1)) continue;
            if (eM == 2 && !(D1 >= D2)) continue;
            if (eM == 3 && !(D0 >= D1 && D1 >= D2)) continue;
            vector<int> subs = (n == 17 && eM == 0 && D0 == 4 && D1 == 4 && D2 == 4)
              ? vector<int>{1, 2, 3, 4} : vector<int>{0};
            for (int sub : subs) {
              M17Case m; m.kind = 3; m.n = n;
              m.tag = "h3_" + to_string(n) + "_" + to_string(eM) + "_" + to_string(D0) + "_" +
                      to_string(D1) + "_" + to_string(D2) + "_" + to_string(sub);
              m.specTuple = "(" + to_string(n) + ", " + to_string(eM) + ", " + to_string(D0) + ", " +
                            to_string(D1) + ", " + to_string(D2) + ", " + to_string(sub) + ")";
              m.ex = {{0, D0}, {1, D1}, {2, D2}};
              m.exExpr = "[(0, " + to_string(D0) + "), (1, " + to_string(D1) + "), (2, " + to_string(D2) + ")]";
              m.initExpr = "(ddInit " + to_string(n) + " (m17EdgesH3 " + to_string(eM) + " " +
                           to_string(D0) + " " + to_string(D1) + " " + to_string(D2) + " " + to_string(sub) +
                           ") (m17NonEdgesH3 " + to_string(sub) + "))";
              int D[3] = {D0, D1, D2};
              int cur = 3, dcur[3] = {};
              for (auto [a, b] : mE) {
                int v = cur++; m.E.push_back({a, v}); m.E.push_back({b, v});
                dcur[a]++; dcur[b]++;
              }
              for (int a = 0; a < 3; a++)
                for (int k = dcur[a]; k < D[a]; k++) m.E.push_back({a, cur++});
              if (sub == 1) {
                m.NonE = {{0,1},{0,2},{1,2},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6}};
              } else if (sub == 2) {
                m.E.push_back({3,4}); m.E.push_back({3,7});
                m.NonE = {{0,1},{0,2},{1,2},{3,5},{3,6},{4,5},{4,6},{5,6}};
              } else if (sub == 3) {
                m.E.push_back({3,4}); m.E.push_back({3,15});
                m.NonE = {{0,1},{0,2},{1,2},{3,5},{3,6},{4,5},{4,6},{5,6}};
              } else if (sub == 4) {
                m.E.push_back({3,4}); m.E.push_back({5,6});
                m.NonE = {{0,1},{0,2},{1,2},{3,5},{3,6},{4,5},{4,6}};
              }
              all.push_back(m);
            }
          }
        }
      }
    }
  }

  // h = 4 (paw graph: n = 16 pos5 = 4; n = 17 pos5 in {0, 1, 3})
  for (auto [n, pos5] : vector<pair<int,int>>{{16, 4}, {17, 0}, {17, 1}, {17, 3}}) {
    M17Case m; m.kind = 4; m.n = n;
    m.tag = "h4_" + to_string(n) + "_" + to_string(pos5);
    m.specTuple = "(" + to_string(n) + ", " + to_string(pos5) + ")";
    m.ex = {{0, pos5 == 0 ? 5 : 4}, {1, pos5 == 1 ? 5 : 4}, {2, 4}, {3, pos5 == 3 ? 5 : 4}};
    m.exExpr = "(m17ExH4 " + to_string(pos5) + ")";
    m.initExpr = "(ddInit " + to_string(n) + " (m17EdgesH4 " + to_string(pos5) + ") [])";
    m.E = {{4,0},{4,1},{5,0},{5,2},{6,1},{6,2},{7,0},{7,3},
           {8,0},{9,1},{10,1},{11,2},{12,2},{13,3},{14,3},{15,3}};
    if (pos5 < 4) m.E.push_back({16, pos5});
    all.push_back(m);
  }

  int fileNo = 0;
  long long grandNodes = 0;
  int curFileNodes = 0;
  string curBody;
  auto writeShard = [&](const vector<int>& extraImports, const string& body, int nodes) {
    char fn[512], mod[64];
    snprintf(mod, sizeof mod, "Certs%02d", fileNo);
    snprintf(fn, sizeof fn, "%s/%s.lean", outdir.c_str(), mod);
    string out = "import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.Defs\n";
    for (int imp : extraImports) {
      char ibuf[128];
      snprintf(ibuf, sizeof ibuf, "import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.Certs%02d\n", imp);
      out += ibuf;
    }
    out += "\n/-!\n# Diameter-free `{C₄, C₈, C₁₆}`-free refutation certificates for Markström `n ∈ {16, 17}`, shard " +
           string(mod) + "\n\n"
           "Generated by `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (`U-DD17`);\n"
           "do not edit by hand. Every certificate is `.far`-free and kernel-checked via `checkDD_sound`.\n-/\n\n"
           "namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17\n\n"
           "open MathProofs.ErdosGyarfas.DiameterFour.Completion\n"
           "open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru\n"
           "open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15\n\n";
    out += body;
    out += "end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17\n";
    writeFile(fn, out);
    fprintf(stderr, "U-DD17 %s: %d nodes\n", mod, nodes);
    fileNo++;
  };
  auto flushFile = [&]() {
    if (curBody.empty()) return;
    writeShard({}, curBody, curFileNodes);
    curBody.clear(); curFileNodes = 0;
  };

  vector<pair<string, string>> lists[5];
  for (auto& c : all) {
    int nc = 0;
    int rt = solveDD16Case(c.n, c.ex, c.E, c.NonE, nc);
    int np = (int)pieces.size();
    auto rList = [&](int k) {
      string t = "[";
      for (int j = 0; j < k; j++) { if (j) t += ", "; t += stateLit(pieces[j].second); }
      return t + "]";
    };
    auto hrExpr = [&](int k) {
      string hr = "refutedDD16_nil";
      for (int j = k - 1; j >= 0; j--) hr = "(refutedDD16_cons " + c.tag + "_p" + to_string(j) + " " + hr + ")";
      return hr;
    };
    if (nc <= 50000) {
      if (curFileNodes > 0 && curFileNodes + nc > 50000) flushFile();
      for (int k = 0; k < np; k++) {
        string pcStr; emitTerm(pcStr, pieces[k].first);
        curBody += "private noncomputable def " + c.tag + "_c" + to_string(k) + " : DDCert :=\n  " + pcStr + "\n\n";
        curBody += "private theorem " + c.tag + "_p" + to_string(k) + " : RefutedDD16 " + to_string(c.n) + " " + c.exExpr +
                   "\n    " + stateLit(pieces[k].second) + " :=\n"
                   "  checkDD_sound (R := " + rList(k) + ") " + hrExpr(k) + " " + c.tag + "_c" + to_string(k) +
                   " _ _ _ (by decide +kernel)\n\n";
      }
      string rtStr; emitTerm(rtStr, rt);
      curBody += "private noncomputable def " + c.tag + "_c : DDCert :=\n  " + rtStr + "\n\n";
      curBody += "theorem " + c.tag + " : RefutedDD16 " + to_string(c.n) + " " + c.exExpr + " " + c.initExpr + " :=\n"
                 "  checkDD_sound (R := " + rList(np) + ") " + hrExpr(np) + " " + c.tag + "_c _ _ _ (by decide +kernel)\n\n";
      curFileNodes += nc;
      if (curFileNodes >= 40000) flushFile();
    } else {
      // Split large cases across consecutive shards of <= 10 pieces (~40k nodes each) to keep Lean RSS <= 2.5 GiB
      flushFile();
      vector<int> prevShards;
      const int batchSz = 10;
      for (int start = 0; start < np; start += batchSz) {
        int end = min(np, start + batchSz);
        string body;
        int bNodes = 0;
        for (int k = start; k < end; k++) {
          string pcStr; emitTerm(pcStr, pieces[k].first);
          bNodes += nodeCount(pieces[k].first);
          body += "private noncomputable def " + c.tag + "_c" + to_string(k) + " : DDCert :=\n  " + pcStr + "\n\n";
          body += "theorem " + c.tag + "_p" + to_string(k) + " : RefutedDD16 " + to_string(c.n) + " " + c.exExpr +
                  "\n    " + stateLit(pieces[k].second) + " :=\n"
                  "  checkDD_sound (R := " + rList(k) + ") " + hrExpr(k) + " " + c.tag + "_c" + to_string(k) +
                  " _ _ _ (by decide +kernel)\n\n";
        }
        bool isLast = (end == np);
        if (isLast) {
          string rtStr; emitTerm(rtStr, rt);
          bNodes += nodeCount(rt);
          body += "private noncomputable def " + c.tag + "_c : DDCert :=\n  " + rtStr + "\n\n";
          body += "theorem " + c.tag + " : RefutedDD16 " + to_string(c.n) + " " + c.exExpr + " " + c.initExpr + " :=\n"
                  "  checkDD_sound (R := " + rList(np) + ") " + hrExpr(np) + " " + c.tag + "_c _ _ _ (by decide +kernel)\n\n";
        }
        int curId = fileNo;
        writeShard(prevShards, body, bNodes);
        prevShards.push_back(curId);
      }
    }
    grandNodes += nc;
    lists[c.kind].push_back({c.specTuple, c.tag});
  }
  flushFile();

  // Emit All.lean assembly module
  string out;
  for (int k = 0; k < fileNo; k++) {
    char buf[128];
    snprintf(buf, sizeof buf, "import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.Certs%02d\n", k);
    out += buf;
  }
  out += "\n/-!\n# Assembly of all `{C₄, C₈, C₁₆}`-free refutation certificates for Markström `n ∈ {16, 17}`\n\n"
         "Generated by `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (`U-DD17`);\n"
         "do not edit by hand.\n-/\n\n"
         "namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17\n\n"
         "open MathProofs.ErdosGyarfas.DiameterFour.Completion\n"
         "open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru\n"
         "open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15\n\n";

  auto emitDispatch = [&](int kind, const string& listName, const string& typeStr,
                          const string& thmName, const string& binders, const string& tupExpr,
                          const string& goalExpr, const string& rflPat) {
    out += "def " + listName + " : List (" + typeStr + ") := [\n";
    for (size_t i = 0; i < lists[kind].size(); i++)
      out += "  " + lists[kind][i].first + (i + 1 < lists[kind].size() ? ",\n" : "]\n\n");
    string simpExtra = (rflPat == "rfl") ? "" : ", Prod.mk.injEq";
    out += "theorem " + thmName + " " + binders + " (h : " + tupExpr + " ∈ " + listName + ") :\n"
           "    " + goalExpr + " := by\n"
           "  simp only [" + listName + ", List.mem_cons, List.not_mem_nil, or_false" + simpExtra + "] at h\n"
           "  rcases h with ";
    for (size_t i = 0; i < lists[kind].size(); i++) {
      if (i) out += " | ";
      out += rflPat;
    }
    out += "\n  exacts [";
    for (size_t i = 0; i < lists[kind].size(); i++) {
      if (i) out += (i % 4 == 0 ? ",\n    " : ", ");
      out += lists[kind][i].second;
    }
    out += "]\n\n";
  };

  emitDispatch(0, "specsH0", "ℕ", "refuted_h0", "(c : ℕ)", "c",
               "RefutedDD16 16 [] (ddInit 16 (m17EdgesH0 c) (m17NonEdgesH0 c))", "rfl");
  emitDispatch(1, "specsH1", "ℕ × ℕ × ℕ × ℕ", "refuted_h1", "(n D t sub : ℕ)", "(n, D, t, sub)",
               "RefutedDD16 n [(0, D)] (ddInit n (m17EdgesH1 D t sub) [])", "⟨rfl, rfl, rfl, rfl⟩");
  emitDispatch(2, "specsH2", "ℕ × ℕ × ℕ × ℕ × ℕ", "refuted_h2", "(n D0 D1 t0 mode : ℕ)", "(n, D0, D1, t0, mode)",
               "RefutedDD16 n [(0, D0), (m17High2 D0 t0 mode, D1)] (ddInit n (ddEdgesH1 D0 t0) [])",
               "⟨rfl, rfl, rfl, rfl, rfl⟩");
  emitDispatch(3, "specsH3", "ℕ × ℕ × ℕ × ℕ × ℕ × ℕ", "refuted_h3", "(n eM D0 D1 D2 sub : ℕ)",
               "(n, eM, D0, D1, D2, sub)",
               "RefutedDD16 n [(0, D0), (1, D1), (2, D2)] (ddInit n (m17EdgesH3 eM D0 D1 D2 sub) (m17NonEdgesH3 sub))",
               "⟨rfl, rfl, rfl, rfl, rfl, rfl⟩");
  emitDispatch(4, "specsH4", "ℕ × ℕ", "refuted_h4", "(n pos5 : ℕ)", "(n, pos5)",
               "RefutedDD16 n (m17ExH4 pos5) (ddInit n (m17EdgesH4 pos5) [])", "⟨rfl, rfl⟩");

  out += "end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17\n";
  writeFile(outdir + "/All.lean", out);
  fprintf(stderr, "U-DD17 GRAND TOTAL: %zu cases (%zu h0, %zu h1, %zu h2, %zu h3, %zu h4), %lld nodes, %d files\n",
          all.size(), lists[0].size(), lists[1].size(), lists[2].size(), lists[3].size(), lists[4].size(), grandNodes, fileNo);
}

// ---------------------------------------------------------------- U-S40 & U-S39 (Single hub orders 40 & 39)

static bool buildL2ChartN(int nVerts, bool mode, const vector<pair<int, int>>& near,
                          const vector<pair<int, int>>& hor,
                          const vector<pair<int, int>>& folds,
                          vector<pair<int, int>>& EOut, vector<int>& brOut) {
  EOut.clear();
  for (int i = 1; i <= 3; i++) EOut.push_back({0, i});
  for (int i = 4; i < 10; i++) EOut.push_back({1 + (i - 4) / 2, i});
  int par[10], br[10];
  if (!mode) {
    EOut.push_back({4, 5});
    int p[10] = {4, 5, 6, 6, 7, 7, 8, 8, 9, 9};
    for (int i = 0; i < 10; i++) { par[i] = p[i]; br[i] = 1 + (p[i] - 4) / 2; }
  } else {
    EOut.push_back({4, 6});
    int p[10] = {4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
    for (int i = 0; i < 10; i++) { par[i] = p[i]; br[i] = 1 + (p[i] - 4) / 2; }
  }
  for (int i = 0; i < 10; i++) EOut.push_back({par[i], 10 + i});
  int cap[20] = {0};
  for (int i = 10; i < 20; i++) cap[i] = 2;
  for (auto [u, ex] : near) cap[u] += ex;
  for (auto [a, b] : hor) {
    if (a == b) return false;
    cap[a]--; cap[b]--;
    EOut.push_back({a, b});
  }
  for (int i = 10; i < 20; i++) if (cap[i] < 0) return false;
  brOut.assign(nVerts, 0);
  int v = 20;
  for (auto [a, b] : folds) {
    if (cap[a] <= 0 || cap[b] <= 0) return false;
    cap[a]--; cap[b]--;
    if (v >= nVerts) return false;
    EOut.push_back({a, v}); EOut.push_back({b, v});
    brOut[v] = br[a - 10];
    v++;
  }
  for (int i = 10; i < 20; i++) {
    for (int c = 0; c < cap[i]; c++) {
      if (v >= nVerts) return false;
      EOut.push_back({i, v});
      brOut[v] = br[i - 10];
      v++;
    }
  }
  return v == nVerts;
}

static int solveUniversalChartTry(int nVerts, const vector<pair<int, int>>& E, int nClosed,
                                  U ignoreMask, int maxPool, int& totalNodesOut) {
  N = nVerts; FULL = (N == 64) ? ~0ULL : bit(N) - 1;
  State S0{};
  for (auto [a, b] : E) addE(S0, a, b);
  for (int i = 0; i < nClosed; i++) S0.S |= bit(i);
  addA(S0, 0, 0);
  uOpenV.clear(); for (int i = nClosed; i < N; i++) uOpenV.push_back(i);
  for (int i = 0; i < N; i++) delta[i] = 3;

  pool.clear(); pieces.clear(); holeStates.clear();
  int rt = -1;
  vector<int> bc;
  if (baseCycleU(S0, bc)) {
    rt = mkl(bc.size() == 4 ? CYC4 : CYC8, 0, bc);
  } else {
    int d[64][64];
    for (int s = 0; s < N; s++) {
      fill(d[s], d[s] + N, 99); d[s][s] = 0;
      queue<int> q; q.push(s);
      while (!q.empty()) {
        int x = q.front(); q.pop();
        for (U z = S0.P[x]; z;) { int y = take(z); if (d[s][y] == 99) { d[s][y] = d[s][x] + 1; q.push(y); } }
      }
    }
    vector<pair<pair<int, int>, vector<int>>> unsafe;
    for (size_t a = 0; a < uOpenV.size(); a++)
      for (size_t b = a + 1; b < uOpenV.size(); b++) {
        vector<int> cyc;
        if (cycleWith(S0, uOpenV[a], uOpenV[b], cyc)) unsafe.push_back({{uOpenV[a], uOpenV[b]}, cyc});
      }
    State S1 = S0;
    for (auto& e : unsafe) addA(S1, e.first.first, e.first.second);
    clauses.clear();
    for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (d[a][b] > 4) {
      int da = 99, db = 99;
      for (int r : uOpenV) { da = min(da, d[a][r]); db = min(db, d[b][r]); }
      if (da + db < 3) continue;
      Clause cl{a, b, {}};
      for (size_t x = 0; x < uOpenV.size(); x++) for (size_t y = x + 1; y < uOpenV.size(); y++) {
        int i = uOpenV[x], j = uOpenV[y];
        if (!(S1.A[i] & bit(j)) && (d[a][i] + d[b][j] <= 3 || d[a][j] + d[b][i] <= 3)) cl.pr.push_back({i, j});
      }
      clauses.push_back(cl);
    }
    openLeaf = false;
    uMaxPool = maxPool;
    rt = solveFastU(S1, ignoreMask);
    uMaxPool = 0;
    if (openLeaf) return -1;
    for (int k = (int)unsafe.size() - 1; k >= 0; k--) {
      int y = mkl(unsafe[k].second.size() == 4 ? CYC4 : CYC8, 0, unsafe[k].second);
      rt = mk(SPLIT, unsafe[k].first.first, unsafe[k].first.second, y, rt);
    }
  }
  totalNodesOut = nodeCount(rt);
  if (!replay(rt, S0)) { fprintf(stderr, "universal try replay failed\n"); exit(1); }
  for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(rt, i)) {
    fprintf(stderr, "universal try cert mentions ignored vertex %d\n", i); exit(1);
  }
  cut(rt, S0);
  for (auto& p : pieces) holeStates.push_back(p.second);
  for (size_t k = 0; k < pieces.size(); k++) {
    if (!replay(pieces[k].first, pieces[k].second)) { fprintf(stderr, "try piece %zu replay failed\n", k); exit(1); }
    for (int i = 0; i < N; i++) if ((ignoreMask & bit(i)) && mentionsHub(pieces[k].first, i)) {
      fprintf(stderr, "try piece %zu mentions ignored vertex %d\n", k, i); exit(1);
    }
  }
  if (!replay(rt, S0)) { fprintf(stderr, "try post-cut root replay failed\n"); exit(1); }
  return rt;
}

static bool mentionsHubAny(int rt, int q) {
  if (mentionsHub(rt, q)) return true;
  for (auto& p : pieces) if (mentionsHub(p.first, q)) return true;
  return false;
}

// Greedy universal set-cover emitter over `hubs`, optionally sharding covering blocks across files
// via `onBlock(blkStr, bnc)` before returning the wrapper theorem string in `wrapOut`.
static int emitHubCoverSharded(string& wrapOut, const string& tag, int nVerts,
                               const vector<pair<int, int>>& E, int nClosed,
                               const string& initExpr, const string& hubSetExpr,
                               const vector<int>& hubs,
                               const function<void(const string&, int)>& onBlock) {
  U allMask = 0;
  for (int h : hubs) allMask |= bit(h);
  int nc = 0;
  int rtAll = solveUniversalChartTry(nVerts, E, nClosed, allMask, 8000, nc);
  if (rtAll >= 0) {
    string blk;
    emitUniversalBlock(blk, tag + "_b0", nVerts, initExpr, hubSetExpr, rtAll, false, 0);
    onBlock(blk, nc);
    wrapOut += "theorem " + tag + " (p D : ℕ) (hp : p ∈ " + hubSetExpr + ") : Refuted " +
               to_string(nVerts) + " [(p, D)] " + initExpr + " :=\n  " + tag + "_b0 p D hp\n\n";
    return nc;
  }
  vector<int> rem = hubs;
  vector<vector<int>> covs;
  int tot = 0;
  while (!rem.empty()) {
    int bid = (int)covs.size();
    string btag = tag + "_b" + to_string(bid);
    int rt = -1, bnc = 0;
    vector<int> cov;
    if (rem.size() > 1) {
      U remMask = 0;
      for (int h : rem) remMask |= bit(h);
      rt = solveUniversalChartTry(nVerts, E, nClosed, remMask, 3000, bnc);
      if (rt >= 0) cov = rem;
    }
    if (rt < 0) {
      int p = rem[0];
      rt = solveUniversalChart(nVerts, E, nClosed, 0, 0, {}, bit(p), bnc);
      for (int q : rem) if (!mentionsHubAny(rt, q)) cov.push_back(q);
      assert(!cov.empty() && find(cov.begin(), cov.end(), p) != cov.end());
    }
    string blk;
    emitUniversalBlock(blk, btag, nVerts, initExpr, listLit(cov), rt, false, 0);
    onBlock(blk, bnc);
    tot += bnc;
    covs.push_back(cov);
    vector<int> nextRem;
    for (int q : rem) if (find(cov.begin(), cov.end(), q) == cov.end()) nextRem.push_back(q);
    rem = nextRem;
  }
  if (covs.size() == 1) {
    wrapOut += "theorem " + tag + " (p D : ℕ) (hp : p ∈ " + hubSetExpr + ") : Refuted " +
               to_string(nVerts) + " [(p, D)] " + initExpr + " :=\n  " + tag + "_b0 p D hp\n\n";
    return tot;
  }
  wrapOut += "theorem " + tag + " (p D : ℕ) (hp : p ∈ " + hubSetExpr + ") : Refuted " +
             to_string(nVerts) + " [(p, D)] " + initExpr + " := by\n";
  for (size_t k = 0; k + 1 < covs.size(); k++) {
    wrapOut += "  by_cases h" + to_string(k) + " : p ∈ " + listLit(covs[k]) + "\n";
    wrapOut += "  · exact " + tag + "_b" + to_string(k) + " p D h" + to_string(k) + "\n";
  }
  wrapOut += "  refine " + tag + "_b" + to_string(covs.size() - 1) + " p D ?_\n";
  wrapOut += "  have hall : ∀ q ∈ " + hubSetExpr + ", ";
  for (size_t k = 0; k + 1 < covs.size(); k++) wrapOut += "q ∉ " + listLit(covs[k]) + " → ";
  wrapOut += "q ∈ " + listLit(covs.back()) + " := by decide\n";
  wrapOut += "  exact hall p hp";
  for (size_t k = 0; k + 1 < covs.size(); k++) wrapOut += " h" + to_string(k);
  wrapOut += "\n\n";
  return tot;
}

static void runUS40(const string& outdir) {
  auto writeFile = [&](const string& fname, const string& body) {
    FILE* f = fopen(fname.c_str(), "w");
    if (!f) { perror(fname.c_str()); exit(1); }
    fputs(body.c_str(), f);
    fclose(f);
  };
  auto ancOf = [](int u) -> int { return (u - 10) / 4 + 1; };
  auto mapEdgeT = [](int code, pair<int, int> e) -> pair<int, int> {
    return minmax(tcFullAut(code, e.first), tcFullAut(code, e.second));
  };
  auto mapListT = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mapEdgeT(code, e));
    sort(r.begin(), r.end());
    return r;
  };
  auto mMapEdge = [](int code, pair<int, int> e) -> pair<int, int> {
    return minmax(mcAut(code, e.first), mcAut(code, e.second));
  };
  auto mMapList = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mMapEdge(code, e));
    sort(r.begin(), r.end());
    return r;
  };

  long long grandTotal = 0;

  // ==================== 1. CertsA2_*.lean + CertsA2.lean (m = false, true, 0h0f) ====================
  {
    vector<int> hubs; for (int p = 20; p < 40; p++) hubs.push_back(p);
    int shardNo = 0, curNodes = 0;
    long long nA2 = 0;
    string curBody, wraps;
    auto flushA2 = [&]() {
      if (curBody.empty()) return;
      char mod[64], fn[512];
      snprintf(mod, sizeof mod, "CertsA2_%02d", shardNo);
      snprintf(fn, sizeof fn, "%s/%s.lean", outdir.c_str(), mod);
      string out =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.Defs\n\n"
        "/-!\n# Certificates for `SingleHub40` (`a₂ = 1`, `0h0f`), shard " + string(mod) + "\n\n"
        "Generated by `certgen.cpp U-S40`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsA2\n\n"
        "open Completion L2Chart SingleHub40.Defs\n\n";
      out += curBody;
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsA2\n";
      writeFile(fn, out);
      fprintf(stderr, "U-S40 %s: %d nodes\n", mod, curNodes);
      curBody.clear(); curNodes = 0; shardNo++;
    };
    auto addA2Block = [&](const string& blk, int bnc) {
      if (curNodes > 0 && curNodes + bnc > 40000) flushA2();
      curBody += blk; curNodes += bnc; nA2 += bnc;
      if (curNodes >= 35000) flushA2();
    };
    for (int mi = 0; mi < 2; mi++) {
      bool mode = (mi == 1);
      string ms = mode ? "true" : "false";
      vector<pair<int, int>> E; vector<int> br;
      assert(buildL2ChartN(40, mode, {}, {}, {}, E, br));
      string initExpr = "(init 40 (L2Chart.E " + ms + " [] [] []) l2cl 0 0)";
      emitHubCoverSharded(wraps, "ref_a2_" + ms, 40, E, 20, initExpr, "s40RimL2", hubs, addA2Block);
    }
    flushA2();
    string out;
    for (int k = 0; k < shardNo; k++) {
      char buf[128]; snprintf(buf, sizeof buf, "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsA2_%02d\n", k);
      out += buf;
    }
    out += "\n/-!\n# Assembly of `SingleHub40` (`a₂ = 1`, `0h0f`) certificates\n\n"
           "Generated by `certgen.cpp U-S40`; do not edit by hand.\n-/\n\n"
           "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsA2\n\n"
           "open Completion L2Chart SingleHub40.Defs\n\n";
    out += wraps;
    out += "theorem refuted_a2 (m : Bool) (p D : ℕ) (hp : p ∈ s40RimL2) :\n"
           "    Refuted 40 [(p, D)] (init 40 (L2Chart.E m [] [] []) l2cl 0 0) := by\n"
           "  cases m\n"
           "  · exact ref_a2_false p D hp\n"
           "  · exact ref_a2_true p D hp\n\n"
           "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsA2\n";
    writeFile(outdir + "/CertsA2.lean", out);
    grandTotal += nA2;
    fprintf(stderr, "U-S40 A2 TOTAL: %lld nodes (%d shards)\n", nA2, shardNo);
  }

  // ==================== 2. CertsB3 & NormalizeB3 (1h0f and 0h2f on MergedChart) ====================
  {
    int mPar[11] = {4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
    int mBr[11]  = {-1, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2};
    vector<pair<int, int>> validMFolds;
    for (int i = 0; i < 11; i++) for (int j = i + 1; j < 11; j++)
      if (mBr[i] >= 0 && mBr[i] == mBr[j] && mPar[i] != mPar[j])
        validMFolds.push_back({10 + i, 10 + j});
    assert(validMFolds.size() == 8);

    struct B3Orb { vector<pair<int, int>> hor, folds; };
    vector<B3Orb> orbs;
    map<pair<int, int>, pair<int, int>> tbl1h;
    map<pair<int, int>, pair<int, int>> tbl2f;

    // 1h0f orbits under mAut (0..63)
    for (int a = 10; a < 21; a++) for (int b = a + 1; b < 21; b++) {
      vector<pair<int, int>> E;
      assert(buildMergedChart(40, {}, {{a, b}}, {}, E));
      int foundIdx = -1, foundCode = -1;
      for (size_t idx = 0; idx < orbs.size() && foundIdx < 0; idx++) {
        if (orbs[idx].hor.size() != 1) continue;
        for (int c = 0; c < 64; c++)
          if (mMapEdge(c, orbs[idx].hor[0]) == make_pair(a, b)) { foundIdx = idx; foundCode = c; break; }
      }
      if (foundIdx < 0) {
        foundIdx = (int)orbs.size(); foundCode = 0;
        orbs.push_back({{{a, b}}, {}});
      }
      tbl1h[{a, b}] = {foundCode, foundIdx};
    }
    int n1hOrbs = (int)orbs.size();

    // 0h2f orbits under mAut (0..63)
    for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) {
      vector<pair<int, int>> fs = {validMFolds[i], validMFolds[j]};
      vector<pair<int, int>> E;
      if (!buildMergedChart(40, {}, {}, fs, E)) continue;
      sort(fs.begin(), fs.end());
      int foundIdx = -1, foundCode = -1;
      for (size_t idx = n1hOrbs; idx < orbs.size() && foundIdx < 0; idx++) {
        for (int c = 0; c < 64; c++)
          if (mMapList(c, orbs[idx].folds) == fs) { foundIdx = idx; foundCode = c; break; }
      }
      if (foundIdx < 0) {
        foundIdx = (int)orbs.size(); foundCode = 0;
        orbs.push_back({{}, fs});
      }
      tbl2f[{i, j}] = {foundCode, foundIdx};
    }
    fprintf(stderr, "U-S40 B3: %d 1h0f orbits + %zu 0h2f orbits = %zu total\n",
            n1hOrbs, orbs.size() - n1hOrbs, orbs.size());

    vector<int> hubs; for (int p = 21; p < 40; p++) hubs.push_back(p);
    int shardNo = 0, curNodes = 0;
    long long totB3 = 0;
    string curBody, wraps;
    auto flushB3 = [&]() {
      if (curBody.empty()) return;
      char mod[64], fn[512];
      snprintf(mod, sizeof mod, "CertsB3_%02d", shardNo);
      snprintf(fn, sizeof fn, "%s/%s.lean", outdir.c_str(), mod);
      string out =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.Defs\n\n"
        "/-!\n# Certificates for `SingleHub40` (`b₃ = 1`), shard " + string(mod) + "\n\n"
        "Generated by `certgen.cpp U-S40`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsB3\n\n"
        "open Completion MergedChart SingleHub40.Defs\n\n";
      out += curBody;
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsB3\n";
      writeFile(fn, out);
      fprintf(stderr, "U-S40 %s: %d nodes\n", mod, curNodes);
      curBody.clear(); curNodes = 0; shardNo++;
    };
    auto addB3Block = [&](const string& blk, int bnc) {
      if (curNodes > 0 && curNodes + bnc > 40000) flushB3();
      curBody += blk; curNodes += bnc; totB3 += bnc;
      if (curNodes >= 35000) flushB3();
    };
    for (size_t idx = 0; idx < orbs.size(); idx++) {
      vector<pair<int, int>> E;
      assert(buildMergedChart(40, {}, orbs[idx].hor, orbs[idx].folds, E));
      string initExpr = "(init 40 (MergedChart.E [] " + pairListLit(orbs[idx].hor) + " " +
                        pairListLit(orbs[idx].folds) + ") mcl 0 0)";
      emitHubCoverSharded(wraps, "ref_b3_" + to_string(idx), 40, E, 21, initExpr, "s40RimM", hubs, addB3Block);
    }
    flushB3();
    grandTotal += totB3;

    // Assembly CertsB3.lean
    {
      string out;
      for (int k = 0; k < shardNo; k++) {
        char buf[128]; snprintf(buf, sizeof buf, "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsB3_%02d\n", k);
        out += buf;
      }
      out += "\n/-!\n# Assembly of `SingleHub40` (`b₃ = 1`) certificates\n\n"
             "Generated by `certgen.cpp U-S40`; do not edit by hand.\n-/\n\n"
             "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsB3\n\n"
             "open Completion MergedChart SingleHub40.Defs\n\n";
      out += wraps;
      out += "def orbitsB3 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [\n";
      for (size_t k = 0; k < orbs.size(); k++) {
        out += "  (" + pairListLit(orbs[k].hor) + ", " + pairListLit(orbs[k].folds) + ")";
        out += (k + 1 < orbs.size() ? ",\n" : "]\n\n");
      }
      out += "theorem refuted_b3 (o : List (ℕ × ℕ) × List (ℕ × ℕ)) (ho : o ∈ orbitsB3)\n"
             "    (p D : ℕ) (hp : p ∈ s40RimM) :\n"
             "    Refuted 40 [(p, D)] (init 40 (MergedChart.E [] o.1 o.2) mcl 0 0) := by\n"
             "  simp only [orbitsB3, List.mem_cons, List.not_mem_nil, or_false] at ho\n"
             "  rcases ho with";
      for (size_t k = 0; k < orbs.size(); k++) out += (k == 0 ? " rfl" : " | rfl");
      out += "\n  exacts [\n";
      for (size_t k = 0; k < orbs.size(); k++)
        out += "    ref_b3_" + to_string(k) + " p D hp" + (k + 1 < orbs.size() ? ",\n" : "]\n\n");
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsB3\n";
      writeFile(outdir + "/CertsB3.lean", out);
    }

    // NormalizeB3.lean
    {
      string nout =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsB3\n\n"
        "/-!\n# Orbit normalization tables for `SingleHub40` (`b₃ = 1`)\n\n"
        "Generated by `certgen.cpp U-S40`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.NormalizeB3\n\n"
        "open MergedChart MixedHub43.Defs SingleHub40.Defs SingleHub40.CertsB3\n\n";
      nout += "def lookupB3_1h (a b : ℕ) : ℕ × (ℕ × ℕ) :=\n  match a * 32 + b with\n";
      for (auto& [ab, cr] : tbl1h) {
        auto rep = orbs[cr.second].hor[0];
        nout += "  | " + to_string(ab.first * 32 + ab.second) + " => (" + to_string(cr.first) + ", (" +
                to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
      }
      nout += "  | _ => (0, (10, 11))\n\n";
      nout += "theorem lookupB3_1h_ok : ∀ a ∈ mparents, ∀ b ∈ mparents, a < b →\n"
              "    let r := lookupB3_1h a b\n"
              "    ([r.2], []) ∈ orbitsB3 ∧ normEdge (mAut r.1) r.2 = (a, b) := by decide +kernel\n\n";
      nout += "def lookupB3_2f (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n  match i * 8 + j with\n";
      for (auto& [ij, cr] : tbl2f) {
        nout += "  | " + to_string(ij.first * 8 + ij.second) + " => (" + to_string(cr.first) + ", " +
                pairListLit(orbs[cr.second].folds) + ")\n";
      }
      nout += "  | _ => (0, [])\n\n";
      nout += "theorem lookupB3_2f_ok : ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, i < j →\n"
              "    let f₁ := validMFolds.getD i (11, 12)\n"
              "    let f₂ := validMFolds.getD j (11, 12)\n"
              "    mIsFeas [] [] [f₁, f₂] = true →\n"
              "    let r := lookupB3_2f i j\n"
              "    ([], r.2) ∈ orbitsB3 ∧ mapsEdgeSet (mAut r.1) r.2 [f₁, f₂] = true := by decide +kernel\n\n";
      nout += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.NormalizeB3\n";
      writeFile(outdir + "/NormalizeB3.lean", nout);
    }
    fprintf(stderr, "U-S40 B3 TOTAL: %lld nodes (%d shards)\n", totB3, shardNo);
  }

  // ==================== 3. CertsTight & NormalizeTight (2h2f and 3h0f on TreeChart) ====================
  {
    vector<pair<int, int>> eligTree, eligNo18, eligNoAB, eligC;
    for (int a = 10; a < 22; a++) for (int b = a + 1; b < 22; b++) {
      if (ancOf(a) != ancOf(b) || ancOf(a) == 3) {
        eligTree.push_back({a, b});
        if (a != 18 && b != 18) eligNo18.push_back({a, b});
        if (ancOf(a) == 3 || ancOf(b) == 3) eligNoAB.push_back({a, b});
        if (ancOf(a) == 3 && ancOf(b) == 3) eligC.push_back({a, b});
      }
    }
    assert(eligTree.size() == 54 && eligNo18.size() == 43 && eligNoAB.size() == 38 && eligC.size() == 6);

    // 2h2f: fixed folds [(18, 20), (18, 21)], codes < 1024 preserving fold set
    vector<pair<int, int>> f2 = {{18, 20}, {18, 21}};
    vector<int> stab2f;
    for (int c = 0; c < 1024; c++) if (mapListT(c, f2) == f2) stab2f.push_back(c);
    vector<vector<pair<int, int>>> orbs2h2f;
    map<int, string> tbl2h2f;
    for (size_t i = 0; i < eligNo18.size(); i++) for (size_t j = i + 1; j < eligNo18.size(); j++) {
      vector<pair<int, int>> hs = {eligNo18[i], eligNo18[j]};
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(40, {}, hs, f2, E, br)) continue;
      sort(hs.begin(), hs.end());
      int foundIdx = -1, foundCode = -1;
      for (size_t idx = 0; idx < orbs2h2f.size() && foundIdx < 0; idx++)
        for (int c : stab2f)
          if (mapListT(c, orbs2h2f[idx]) == hs) { foundIdx = idx; foundCode = c; break; }
      if (foundIdx < 0) { foundIdx = (int)orbs2h2f.size(); foundCode = 0; orbs2h2f.push_back(hs); }
      tbl2h2f[(int)(i * 64 + j)] = "(" + to_string(foundCode) + ", " + pairListLit(orbs2h2f[foundIdx]) + ")";
    }

    // 3h0f: folds [], codes < 1024
    vector<vector<pair<int, int>>> orbs3h0f;
    auto findOrAdd3h0f = [&](vector<pair<int, int>> hs, int& codeOut) -> int {
      sort(hs.begin(), hs.end());
      for (size_t idx = 0; idx < orbs3h0f.size(); idx++)
        for (int c = 0; c < 1024; c++)
          if (mapListT(c, orbs3h0f[idx]) == hs) { codeOut = c; return (int)idx; }
      codeOut = 0;
      orbs3h0f.push_back(hs);
      return (int)orbs3h0f.size() - 1;
    };
    map<int, string> tbl3hAB, tbl3hAC, tbl3hC;
    for (size_t i = 0; i < eligTree.size(); i++) for (size_t j = i + 1; j < eligTree.size(); j++) {
      if (eligTree[i] == make_pair(10, 14) || eligTree[j] == make_pair(10, 14)) continue;
      vector<pair<int, int>> hs = {{10, 14}, eligTree[i], eligTree[j]};
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(40, {}, hs, {}, E, br)) continue;
      int code = 0; int idx = findOrAdd3h0f(hs, code);
      tbl3hAB[(int)(i * 64 + j)] = "(" + to_string(code) + ", " + pairListLit(orbs3h0f[idx]) + ")";
    }
    for (size_t i = 0; i < eligNoAB.size(); i++) for (size_t j = i + 1; j < eligNoAB.size(); j++) {
      if (eligNoAB[i] == make_pair(10, 18) || eligNoAB[j] == make_pair(10, 18)) continue;
      vector<pair<int, int>> hs = {{10, 18}, eligNoAB[i], eligNoAB[j]};
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(40, {}, hs, {}, E, br)) continue;
      int code = 0; int idx = findOrAdd3h0f(hs, code);
      tbl3hAC[(int)(i * 64 + j)] = "(" + to_string(code) + ", " + pairListLit(orbs3h0f[idx]) + ")";
    }
    for (size_t i = 0; i < eligC.size(); i++)
      for (size_t j = i + 1; j < eligC.size(); j++)
        for (size_t k = j + 1; k < eligC.size(); k++) {
          vector<pair<int, int>> hs = {eligC[i], eligC[j], eligC[k]};
          vector<pair<int, int>> E; vector<int> br;
          if (!buildTreeChart(40, {}, hs, {}, E, br)) continue;
          int code = 0; int idx = findOrAdd3h0f(hs, code);
          tbl3hC[(int)(i * 36 + j * 6 + k)] = "(" + to_string(code) + ", " + pairListLit(orbs3h0f[idx]) + ")";
        }

    // Solve all 2h2f and 3h0f orbits universally ignoring branch 3 rim!
    struct TightEntry { vector<pair<int, int>> hor; string certStr; };
    struct CutEntry { vector<pair<int, int>> hor; string tag; string blk; };
    vector<TightEntry> ent2h2f, ent3h0f;
    vector<CutEntry> cut2h2f, cut3h0f;
    long long n2h2f = 0, n3h0f = 0;
    for (size_t idx = 0; idx < orbs2h2f.size(); idx++) {
      auto& hs = orbs2h2f[idx];
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(40, {}, hs, f2, E, br));
      U hmask = 0; for (int v = 22; v < 40; v++) if (br[v] == 3) hmask |= bit(v);
      int nc = 0;
      int rt = solveUniversalChart(40, E, 22, 0, 0, {}, hmask, nc);
      if (pieces.empty()) {
        string cs; emitTerm(cs, rt);
        ent2h2f.push_back({hs, cs});
      } else {
        string tag = "cut2h2f_" + to_string(idx), blk;
        string hsLit = pairListLit(hs);
        emitUniversalBlock(blk, tag, 40, "(init 40 (TreeChart.E [] " + hsLit + " [(18, 20), (18, 21)]) cl 0 0)",
                           "(branchRim 40 [] " + hsLit + " [(18, 20), (18, 21)] 3)", rt, false, 0);
        cut2h2f.push_back({hs, tag, blk});
      }
      n2h2f += nc;
    }
    for (size_t idx = 0; idx < orbs3h0f.size(); idx++) {
      auto& hs = orbs3h0f[idx];
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(40, {}, hs, {}, E, br));
      U hmask = 0; for (int v = 22; v < 40; v++) if (br[v] == 3) hmask |= bit(v);
      int nc = 0;
      int rt = solveUniversalChart(40, E, 22, 0, 0, {}, hmask, nc);
      if (pieces.empty()) {
        string cs; emitTerm(cs, rt);
        ent3h0f.push_back({hs, cs});
      } else {
        string tag = "cut3h0f_" + to_string(idx), blk;
        string hsLit = pairListLit(hs);
        emitUniversalBlock(blk, tag, 40, "(init 40 (TreeChart.E [] " + hsLit + " []) cl 0 0)",
                           "(branchRim 40 [] " + hsLit + " [] 3)", rt, false, 0);
        cut3h0f.push_back({hs, tag, blk});
      }
      n3h0f += nc;
    }
    grandTotal += n2h2f + n3h0f;
    fprintf(stderr, "U-S40 Tight: %zu 2h2f (%zu cut, %lld nodes) + %zu 3h0f (%zu cut, %lld nodes)\n",
            orbs2h2f.size(), cut2h2f.size(), n2h2f, orbs3h0f.size(), cut3h0f.size(), n3h0f);

    // Emit CertsTight.lean using compact chunked List.all verification + individual cut blocks!
    {
      string out =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.Defs\n\n"
        "/-!\n# Certificates for `SingleHub40` (`FarTight`: `2h2f` and `3h0f`)\n\n"
        "Generated by `certgen.cpp U-S40`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsTight\n\n"
        "open Completion TreeChart SingleHub40.Defs\n\n"
        "private noncomputable def checkTight40 (folds : List (ℕ × ℕ)) (entry : List (ℕ × ℕ) × Cert) : Bool :=\n"
        "  let st := init 40 (TreeChart.E [] entry.1 folds) cl 0 0\n"
        "  check 40 [] [] entry.2 st.1 st.2.1 st.2.2 &&\n"
        "  (branchRim 40 [] entry.1 folds 3).all fun p => !mentions entry.2 p\n\n";

      auto emitTightFamily = [&](const string& fam, const string& foldsExpr,
                                 const string& orbName, const string& thmName,
                                 const vector<TightEntry>& vec, const vector<CutEntry>& cuts) {
        for (auto& ce : cuts) out += ce.blk;
        int chunkSz = 40;
        int nCh = ((int)vec.size() + chunkSz - 1) / chunkSz;
        for (int ci = 0; ci < nCh; ci++) {
          int lo = ci * chunkSz, hi = min((int)vec.size(), lo + chunkSz);
          out += "private def " + fam + "Ch" + to_string(ci) + " : List (List (ℕ × ℕ) × Cert) := [\n";
          for (int k = lo; k < hi; k++)
            out += "  (" + pairListLit(vec[k].hor) + ", " + vec[k].certStr + ")" +
                   (k + 1 < hi ? ",\n" : "]\n\n");
          out += "def " + fam + "Ch" + to_string(ci) + "Orbits : List (List (ℕ × ℕ)) := [\n";
          for (int k = lo; k < hi; k++)
            out += "  " + pairListLit(vec[k].hor) + (k + 1 < hi ? ",\n" : "]\n\n");
          out += "private theorem " + fam + "Ch" + to_string(ci) + "Orbits_eq : " +
                 fam + "Ch" + to_string(ci) + "Orbits = " + fam + "Ch" + to_string(ci) + ".map Prod.fst := rfl\n";
          out += "private theorem " + fam + "Ch" + to_string(ci) + "_ok :\n"
                 "    (" + fam + "Ch" + to_string(ci) + ".all (checkTight40 " + foldsExpr + ")) = true := by decide +kernel\n\n";
        }
        out += "def " + orbName + " : List (List (ℕ × ℕ)) :=\n  ";
        for (size_t k = 0; k < cuts.size(); k++) out += pairListLit(cuts[k].hor) + " :: ";
        if (!cuts.empty()) out += "(";
        for (int ci = 0; ci < nCh; ci++)
          out += (ci ? " ++ " : "") + fam + "Ch" + to_string(ci) + "Orbits";
        if (!cuts.empty()) out += ")";
        out += "\n\n";
        out += "theorem " + thmName + " (hor : List (ℕ × ℕ)) (ho : hor ∈ " + orbName + ")\n"
               "    (p D : ℕ) (hp : p ∈ branchRim 40 [] hor " + foldsExpr + " 3) :\n"
               "    Refuted 40 [(p, D)] (init 40 (TreeChart.E [] hor " + foldsExpr + ") cl 0 0) := by\n";
        string pat = "h0";
        for (int ci = 1; ci < nCh; ci++) pat = "(" + pat + " | h" + to_string(ci) + ")";
        if (!cuts.empty()) {
          out += "  simp only [" + orbName + ", List.mem_cons] at ho\n";
          out += "  rcases ho with";
          for (size_t k = 0; k < cuts.size(); k++) out += (k ? " | rfl" : " rfl");
          out += " | hbulk\n";
          for (size_t k = 0; k < cuts.size(); k++)
            out += "  · exact " + cuts[k].tag + " p D hp\n";
          out += "  have hfind : ∃ c, checkTight40 " + foldsExpr + " (hor, c) = true := by\n";
          if (nCh == 1) {
            out += "    rw [" + fam + "Ch0Orbits_eq, List.mem_map] at hbulk\n"
                   "    obtain ⟨⟨h', c⟩, hmem, rfl⟩ := hbulk\n"
                   "    exact ⟨c, List.all_eq_true.mp " + fam + "Ch0_ok _ hmem⟩\n";
          } else {
            out += "    simp only [List.mem_append] at hbulk\n"
                   "    rcases hbulk with " + pat + "\n";
            for (int ci = 0; ci < nCh; ci++)
              out += "    · rw [" + fam + "Ch" + to_string(ci) + "Orbits_eq, List.mem_map] at h" + to_string(ci) + "\n"
                     "      obtain ⟨⟨h', c⟩, hmem, rfl⟩ := h" + to_string(ci) + "\n"
                     "      exact ⟨c, List.all_eq_true.mp " + fam + "Ch" + to_string(ci) + "_ok _ hmem⟩\n";
          }
        } else {
          out += "  have hfind : ∃ c, checkTight40 " + foldsExpr + " (hor, c) = true := by\n";
          if (nCh == 1) {
            out += "    simp only [" + orbName + "] at ho\n"
                   "    rw [" + fam + "Ch0Orbits_eq, List.mem_map] at ho\n"
                   "    obtain ⟨⟨h', c⟩, hmem, rfl⟩ := ho\n"
                   "    exact ⟨c, List.all_eq_true.mp " + fam + "Ch0_ok _ hmem⟩\n";
          } else {
            out += "    simp only [" + orbName + ", List.mem_append] at ho\n"
                   "    rcases ho with " + pat + "\n";
            for (int ci = 0; ci < nCh; ci++)
              out += "    · rw [" + fam + "Ch" + to_string(ci) + "Orbits_eq, List.mem_map] at h" + to_string(ci) + "\n"
                     "      obtain ⟨⟨h', c⟩, hmem, rfl⟩ := h" + to_string(ci) + "\n"
                     "      exact ⟨c, List.all_eq_true.mp " + fam + "Ch" + to_string(ci) + "_ok _ hmem⟩\n";
          }
        }
        out += "  obtain ⟨c, hc⟩ := hfind\n"
               "  dsimp only [checkTight40, init] at hc\n"
               "  simp only [Bool.and_eq_true] at hc\n"
               "  have hnm : mentions c p = false := by simpa using List.all_eq_true.mp hc.2 p hp\n"
               "  exact check_sound (R := []) refuted_nil c _ _ _ (check_one_of_nil _ _ _ hnm hc.1)\n\n";
      };

      emitTightFamily("t2h2f", "[(18, 20), (18, 21)]", "orbitsT2h2f", "refuted_t2h2f", ent2h2f, cut2h2f);
      emitTightFamily("t3h0f", "[]", "orbitsT3h0f", "refuted_t3h0f", ent3h0f, cut3h0f);
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsTight\n";
      writeFile(outdir + "/CertsTight.lean", out);
    }

    // Emit NormalizeTight.lean
    {
      string nout =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.CertsTight\n\n"
        "/-!\n# Orbit normalization tables for `SingleHub40` (`FarTight`: `2h2f` and `3h0f`)\n\n"
        "Generated by `certgen.cpp U-S40`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.NormalizeTight\n\n"
        "open RootedTree TreeChart MixedHub43.Defs SingleHub40.Defs SingleHub40.CertsTight\n\n";

      // Anchor normalizers for AB -> (10,14) and AC/BC -> (10,18) using fullAut code < 1024
      nout += "def normAB (a b : ℕ) : ℕ :=\n  match a * 32 + b with\n";
      for (auto [a, b] : eligTree) if (ancOf(a) != 3 && ancOf(b) != 3) {
        int fc = -1;
        for (int c = 0; c < 1024; c++) if (mapEdgeT(c, {10, 14}) == make_pair(a, b)) { fc = c; break; }
        assert(fc >= 0);
        nout += "  | " + to_string(a * 32 + b) + " => " + to_string(fc) + "\n";
      }
      nout += "  | _ => 0\n\n"
              "theorem normAB_ok : ∀ e ∈ eligHorTree, anc e.1 ≠ 3 → anc e.2 ≠ 3 →\n"
              "    normAB e.1 e.2 < 1024 ∧ normEdge (fullAut (normAB e.1 e.2)) (10, 14) = e := by decide +kernel\n\n";

      nout += "def normAC (a b : ℕ) : ℕ :=\n  match a * 32 + b with\n";
      for (auto [a, b] : eligNoAB) if (ancOf(a) != 3 && ancOf(b) == 3) {
        int fc = -1;
        for (int c = 0; c < 1024; c++) if (mapEdgeT(c, {10, 18}) == make_pair(a, b)) { fc = c; break; }
        assert(fc >= 0);
        nout += "  | " + to_string(a * 32 + b) + " => " + to_string(fc) + "\n";
      }
      nout += "  | _ => 0\n\n"
              "theorem normAC_ok : ∀ e ∈ eligHorNoAB, anc e.1 ≠ 3 → anc e.2 = 3 →\n"
              "    normAC e.1 e.2 < 1024 ∧ normEdge (fullAut (normAC e.1 e.2)) (10, 18) = e := by decide +kernel\n\n";

      // 2h2f lookup
      nout += "def lookup2h2f (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n";
      emitTwoLevelMatch(nout, "i * 64 + j", tbl2h2f, "(0, [])", 64);
      nout += "\n";
      for (int c = 0; c < 2; c++) {
        int lo = c == 0 ? 0 : 21, hi = c == 0 ? 21 : 43;
        nout += "private theorem lookup2h2f_ok_" + to_string(c) + " :\n"
                "    ∀ i ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "), ∀ j ∈ List.range 43, i < j →\n"
                "    let e₁ := eligHorNo18.getD i (10, 14); let e₂ := eligHorNo18.getD j (10, 14)\n"
                "    isFeas [] [e₁, e₂] [(18, 20), (18, 21)] = true →\n"
                "    let r := lookup2h2f i j\n"
                "    r.1 < 1024 ∧ mapsEdgeSet (fullAut r.1) [(18, 20), (18, 21)] [(18, 20), (18, 21)] = true ∧\n"
                "    r.2 ∈ orbitsT2h2f ∧ mapsEdgeSet (fullAut r.1) r.2 [e₁, e₂] = true := by decide +kernel\n\n";
      }
      nout += "theorem lookup2h2f_ok {i j : ℕ} (hi : i < 43) (hj : j < 43) (hij : i < j)\n"
              "    (hf : isFeas [] [eligHorNo18.getD i (10, 14), eligHorNo18.getD j (10, 14)] [(18, 20), (18, 21)] = true) :\n"
              "    let r := lookup2h2f i j\n"
              "    r.1 < 1024 ∧ mapsEdgeSet (fullAut r.1) [(18, 20), (18, 21)] [(18, 20), (18, 21)] = true ∧\n"
              "    r.2 ∈ orbitsT2h2f ∧ mapsEdgeSet (fullAut r.1) r.2 [eligHorNo18.getD i (10, 14), eligHorNo18.getD j (10, 14)] = true := by\n"
              "  by_cases h0 : i < 21\n"
              "  · exact lookup2h2f_ok_0 i (List.mem_map.mpr ⟨i, List.mem_range.mpr h0, by omega⟩) j (List.mem_range.mpr hj) hij hf\n"
              "  · exact lookup2h2f_ok_1 i (List.mem_map.mpr ⟨i - 21, List.mem_range.mpr (by omega), by omega⟩) j (List.mem_range.mpr hj) hij hf\n\n";

      // 3h0f AB lookup (54 edges, 3 chunks of 18)
      nout += "def lookup3h0f_AB (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n";
      emitTwoLevelMatch(nout, "i * 64 + j", tbl3hAB, "(0, [])", 64);
      nout += "\n";
      for (int c = 0; c < 3; c++) {
        int lo = c * 18, hi = (c + 1) * 18;
        nout += "private theorem lookup3h0f_AB_ok_" + to_string(c) + " :\n"
                "    ∀ i ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "), ∀ j ∈ List.range 54, i < j →\n"
                "    let e₁ := eligHorTree.getD i (10, 14); let e₂ := eligHorTree.getD j (10, 14)\n"
                "    e₁ ≠ (10, 14) → e₂ ≠ (10, 14) → isFeas [] [(10, 14), e₁, e₂] [] = true →\n"
                "    let r := lookup3h0f_AB i j\n"
                "    r.1 < 1024 ∧ r.2 ∈ orbitsT3h0f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 14), e₁, e₂] = true := by decide +kernel\n\n";
      }
      nout += "theorem lookup3h0f_AB_ok {i j : ℕ} (hi : i < 54) (hj : j < 54) (hij : i < j)\n"
              "    (h1 : eligHorTree.getD i (10, 14) ≠ (10, 14)) (h2 : eligHorTree.getD j (10, 14) ≠ (10, 14))\n"
              "    (hf : isFeas [] [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)] [] = true) :\n"
              "    let r := lookup3h0f_AB i j\n"
              "    r.1 < 1024 ∧ r.2 ∈ orbitsT3h0f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)] = true := by\n"
              "  by_cases h0 : i < 18\n"
              "  · exact lookup3h0f_AB_ok_0 i (List.mem_map.mpr ⟨i, List.mem_range.mpr h0, by omega⟩) j (List.mem_range.mpr hj) hij h1 h2 hf\n"
              "  · by_cases h1' : i < 36\n"
              "    · exact lookup3h0f_AB_ok_1 i (List.mem_map.mpr ⟨i - 18, List.mem_range.mpr (by omega), by omega⟩) j (List.mem_range.mpr hj) hij h1 h2 hf\n"
              "    · exact lookup3h0f_AB_ok_2 i (List.mem_map.mpr ⟨i - 36, List.mem_range.mpr (by omega), by omega⟩) j (List.mem_range.mpr hj) hij h1 h2 hf\n\n";

      // 3h0f AC lookup (38 edges, 2 chunks of 19)
      nout += "def lookup3h0f_AC (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n";
      emitTwoLevelMatch(nout, "i * 64 + j", tbl3hAC, "(0, [])", 64);
      nout += "\n";
      for (int c = 0; c < 2; c++) {
        int lo = c * 19, hi = (c + 1) * 19;
        nout += "private theorem lookup3h0f_AC_ok_" + to_string(c) + " :\n"
                "    ∀ i ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "), ∀ j ∈ List.range 38, i < j →\n"
                "    let e₁ := eligHorNoAB.getD i (10, 18); let e₂ := eligHorNoAB.getD j (10, 18)\n"
                "    e₁ ≠ (10, 18) → e₂ ≠ (10, 18) → isFeas [] [(10, 18), e₁, e₂] [] = true →\n"
                "    let r := lookup3h0f_AC i j\n"
                "    r.1 < 1024 ∧ r.2 ∈ orbitsT3h0f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 18), e₁, e₂] = true := by decide +kernel\n\n";
      }
      nout += "theorem lookup3h0f_AC_ok {i j : ℕ} (hi : i < 38) (hj : j < 38) (hij : i < j)\n"
              "    (h1 : eligHorNoAB.getD i (10, 18) ≠ (10, 18)) (h2 : eligHorNoAB.getD j (10, 18) ≠ (10, 18))\n"
              "    (hf : isFeas [] [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)] [] = true) :\n"
              "    let r := lookup3h0f_AC i j\n"
              "    r.1 < 1024 ∧ r.2 ∈ orbitsT3h0f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)] = true := by\n"
              "  by_cases h0 : i < 19\n"
              "  · exact lookup3h0f_AC_ok_0 i (List.mem_map.mpr ⟨i, List.mem_range.mpr h0, by omega⟩) j (List.mem_range.mpr hj) hij h1 h2 hf\n"
              "  · exact lookup3h0f_AC_ok_1 i (List.mem_map.mpr ⟨i - 19, List.mem_range.mpr (by omega), by omega⟩) j (List.mem_range.mpr hj) hij h1 h2 hf\n\n";

      // 3h0f C lookup (6 edges, all C(6,3) triples)
      nout += "def lookup3h0f_C (i j k : ℕ) : ℕ × List (ℕ × ℕ) :=\n  match i * 36 + j * 6 + k with\n";
      for (auto& [key, val] : tbl3hC) nout += "  | " + to_string(key) + " => " + val + "\n";
      nout += "  | _ => (0, [])\n\n"
              "theorem lookup3h0f_C_ok : ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, ∀ k ∈ List.range 6,\n"
              "    i < j → j < k →\n"
              "    let e₁ := eligHorC.getD i (18, 19); let e₂ := eligHorC.getD j (18, 19); let e₃ := eligHorC.getD k (18, 19)\n"
              "    isFeas [] [e₁, e₂, e₃] [] = true →\n"
              "    let r := lookup3h0f_C i j k\n"
              "    r.1 < 1024 ∧ r.2 ∈ orbitsT3h0f ∧ mapsEdgeSet (fullAut r.1) r.2 [e₁, e₂, e₃] = true := by decide +kernel\n\n"
              "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.NormalizeTight\n";
      writeFile(outdir + "/NormalizeTight.lean", nout);
    }
  }
  fprintf(stderr, "U-S40 GRAND TOTAL: %lld nodes\n", grandTotal);
}

static void runUS39(const string& outdir) {
  auto writeFile = [&](const string& fname, const string& body) {
    FILE* f = fopen(fname.c_str(), "w");
    if (!f) { perror(fname.c_str()); exit(1); }
    fputs(body.c_str(), f);
    fclose(f);
  };
  auto ancOf = [](int u) -> int { return (u - 10) / 4 + 1; };
  auto mapEdgeT = [](int code, pair<int, int> e) -> pair<int, int> {
    return minmax(tcFullAut(code, e.first), tcFullAut(code, e.second));
  };
  auto mapListT = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mapEdgeT(code, e));
    sort(r.begin(), r.end());
    return r;
  };
  auto mMapEdge = [](int code, pair<int, int> e) -> pair<int, int> {
    return minmax(mcAut(code, e.first), mcAut(code, e.second));
  };
  auto mMapList = [&](int code, const vector<pair<int, int>>& es) {
    vector<pair<int, int>> r;
    for (auto e : es) r.push_back(mMapEdge(code, e));
    sort(r.begin(), r.end());
    return r;
  };
  auto l2MapEdge = [](bool mode, int code, pair<int, int> e) -> pair<int, int> {
    return minmax(l2AutC(mode, code, e.first), l2AutC(mode, code, e.second));
  };

  long long grandTotal = 0;

  // ==================== 1. CertsA2 & NormalizeA2 (0h1f on L2Chart) ====================
  {
    vector<pair<int, int>> vf[2];
    int p0[10] = {4, 5, 6, 6, 7, 7, 8, 8, 9, 9};
    int p1[10] = {4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
    for (int mi = 0; mi < 2; mi++) {
      int* p = mi ? p1 : p0;
      for (int a = 0; a < 10; a++) for (int b = a + 1; b < 10; b++)
        if ((p[a] - 4) / 2 == (p[b] - 4) / 2 && p[a] != p[b])
          vf[mi].push_back({10 + a, 10 + b});
    }
    assert(vf[0].size() == 9 && vf[1].size() == 8);

    struct A2Orb { bool mode; pair<int, int> fold; };
    vector<A2Orb> orbs;
    map<pair<int, pair<int, int>>, pair<int, int>> tblA2;
    for (int mi = 0; mi < 2; mi++) {
      bool mode = (mi == 1);
      int nAut = mode ? 64 : 256;
      for (auto fd : vf[mi]) {
        int foundIdx = -1, foundCode = -1;
        for (size_t idx = 0; idx < orbs.size() && foundIdx < 0; idx++) {
          if (orbs[idx].mode != mode) continue;
          for (int c = 0; c < nAut; c++)
            if (l2MapEdge(mode, c, orbs[idx].fold) == fd) { foundIdx = idx; foundCode = c; break; }
        }
        if (foundIdx < 0) { foundIdx = (int)orbs.size(); foundCode = 0; orbs.push_back({mode, fd}); }
        tblA2[{mi, fd}] = {foundCode, foundIdx};
      }
    }
    fprintf(stderr, "U-S39 A2: %zu orbits\n", orbs.size());

    vector<int> hubs; for (int p = 20; p < 39; p++) hubs.push_back(p);
    int shardNo = 0, curNodes = 0;
    long long nA2 = 0;
    string curBody, wraps;
    auto flushA2 = [&]() {
      if (curBody.empty()) return;
      char mod[64], fn[512];
      snprintf(mod, sizeof mod, "CertsA2_%02d", shardNo);
      snprintf(fn, sizeof fn, "%s/%s.lean", outdir.c_str(), mod);
      string out =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.Defs\n\n"
        "/-!\n# Certificates for `SingleHub39` (`a₂ = 1`, `0h1f`), shard " + string(mod) + "\n\n"
        "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsA2\n\n"
        "open Completion L2Chart SingleHub39.Defs\n\n";
      out += curBody;
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsA2\n";
      writeFile(fn, out);
      fprintf(stderr, "U-S39 %s: %d nodes\n", mod, curNodes);
      curBody.clear(); curNodes = 0; shardNo++;
    };
    auto addA2Block = [&](const string& blk, int bnc) {
      if (curNodes > 0 && curNodes + bnc > 40000) flushA2();
      curBody += blk; curNodes += bnc; nA2 += bnc;
      if (curNodes >= 35000) flushA2();
    };
    for (size_t idx = 0; idx < orbs.size(); idx++) {
      auto [mode, fd] = orbs[idx];
      string ms = mode ? "true" : "false";
      vector<pair<int, int>> E; vector<int> br;
      assert(buildL2ChartN(39, mode, {}, {}, {fd}, E, br));
      string initExpr = "(init 39 (L2Chart.E " + ms + " [] [] [(" + to_string(fd.first) + ", " +
                        to_string(fd.second) + ")]) l2cl 0 0)";
      emitHubCoverSharded(wraps, "ref_a2_" + to_string(idx), 39, E, 20, initExpr, "s39RimL2", hubs, addA2Block);
    }
    flushA2();
    string out;
    for (int k = 0; k < shardNo; k++) {
      char buf[128]; snprintf(buf, sizeof buf, "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsA2_%02d\n", k);
      out += buf;
    }
    out += "\n/-!\n# Assembly of `SingleHub39` (`a₂ = 1`, `0h1f`) certificates\n\n"
           "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
           "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsA2\n\n"
           "open Completion L2Chart SingleHub39.Defs\n\n";
    out += wraps;
    out += "def orbitsA2 : List (Bool × (ℕ × ℕ)) := [\n";
    for (size_t k = 0; k < orbs.size(); k++)
      out += "  (" + string(orbs[k].mode ? "true" : "false") + ", (" + to_string(orbs[k].fold.first) + ", " +
             to_string(orbs[k].fold.second) + "))" + (k + 1 < orbs.size() ? ",\n" : "]\n\n");
    out += "theorem refuted_a2 (o : Bool × (ℕ × ℕ)) (ho : o ∈ orbitsA2) (p D : ℕ) (hp : p ∈ s39RimL2) :\n"
           "    Refuted 39 [(p, D)] (init 39 (L2Chart.E o.1 [] [] [o.2]) l2cl 0 0) := by\n"
           "  simp only [orbitsA2, List.mem_cons, List.not_mem_nil, or_false] at ho\n"
           "  rcases ho with";
    for (size_t k = 0; k < orbs.size(); k++) out += (k == 0 ? " rfl" : " | rfl");
    out += "\n  exacts [\n";
    for (size_t k = 0; k < orbs.size(); k++)
      out += "    ref_a2_" + to_string(k) + " p D hp" + (k + 1 < orbs.size() ? ",\n" : "]\n\n");
    out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsA2\n";
    writeFile(outdir + "/CertsA2.lean", out);
    grandTotal += nA2;
    fprintf(stderr, "U-S39 A2 TOTAL: %lld nodes (%d shards)\n", nA2, shardNo);

    // NormalizeA2.lean
    {
      string nout =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsA2\n\n"
        "/-!\n# Orbit normalization table for `SingleHub39` (`a₂ = 1`, `0h1f`)\n\n"
        "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeA2\n\n"
        "open L2Chart MixedHub43.Defs SingleHub39.CertsA2\n\n"
        "def lookupA2 (m : Bool) (u v : ℕ) : ℕ × (ℕ × ℕ) :=\n"
        "  match m, u, v with\n";
      for (auto& [k, cr] : tblA2) {
        auto rep = orbs[cr.second].fold;
        nout += "  | " + string(k.first ? "true" : "false") + ", " + to_string(k.second.first) + ", " +
                to_string(k.second.second) + " => (" + to_string(cr.first) + ", (" +
                to_string(rep.first) + ", " + to_string(rep.second) + "))\n";
      }
      nout += "  | _, _, _ => (0, (10, 11))\n\n"
              "theorem lookupA2_ok (m : Bool) : ∀ fd ∈ l2ValidFolds m,\n"
              "    let r := lookupA2 m fd.1 fd.2\n"
              "    (m, r.2) ∈ orbitsA2 ∧ normEdge (l2Aut m r.1) r.2 = fd := by\n"
              "  cases m <;> decide +kernel\n\n"
              "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeA2\n";
      writeFile(outdir + "/NormalizeA2.lean", nout);
    }
  }

  // ==================== 2. CertsB3 & NormalizeB3 (1h1f and 0h3f on MergedChart) ====================
  {
    int mPar[11] = {4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9};
    int mBr[11]  = {-1, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2};
    vector<pair<int, int>> validMFolds;
    for (int i = 0; i < 11; i++) for (int j = i + 1; j < 11; j++)
      if (mBr[i] >= 0 && mBr[i] == mBr[j] && mPar[i] != mPar[j])
        validMFolds.push_back({10 + i, 10 + j});
    assert(validMFolds.size() == 8);

    struct B3Orb { vector<pair<int, int>> hor, folds; };
    vector<B3Orb> orbs;
    map<int, string> tbl1h1f, tbl0h3f;

    // 1h1f
    for (int a = 10; a < 21; a++) for (int b = a + 1; b < 21; b++)
      for (int fi = 0; fi < 8; fi++) {
        vector<pair<int, int>> hs = {{a, b}}, fs = {validMFolds[fi]};
        vector<pair<int, int>> E;
        if (!buildMergedChart(39, {}, hs, fs, E)) continue;
        int foundIdx = -1, foundCode = -1;
        for (size_t idx = 0; idx < orbs.size() && foundIdx < 0; idx++) {
          if (orbs[idx].hor.size() != 1) continue;
          for (int c = 0; c < 64; c++)
            if (mMapEdge(c, orbs[idx].hor[0]) == hs[0] && mMapEdge(c, orbs[idx].folds[0]) == fs[0]) {
              foundIdx = idx; foundCode = c; break;
            }
        }
        if (foundIdx < 0) { foundIdx = (int)orbs.size(); foundCode = 0; orbs.push_back({hs, fs}); }
        int key = ((a - 10) * 16 + (b - 10)) * 8 + fi;
        tbl1h1f[key] = "(" + to_string(foundCode) + ", (" + pairListLit(orbs[foundIdx].hor) + ", " +
                       pairListLit(orbs[foundIdx].folds) + "))";
      }
    int n1h1fOrbs = (int)orbs.size();

    // 0h3f
    for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) for (int k = j + 1; k < 8; k++) {
      vector<pair<int, int>> fs = {validMFolds[i], validMFolds[j], validMFolds[k]};
      vector<pair<int, int>> E;
      if (!buildMergedChart(39, {}, {}, fs, E)) continue;
      sort(fs.begin(), fs.end());
      int foundIdx = -1, foundCode = -1;
      for (size_t idx = n1h1fOrbs; idx < orbs.size() && foundIdx < 0; idx++) {
        for (int c = 0; c < 64; c++)
          if (mMapList(c, orbs[idx].folds) == fs) { foundIdx = idx; foundCode = c; break; }
      }
      if (foundIdx < 0) { foundIdx = (int)orbs.size(); foundCode = 0; orbs.push_back({{}, fs}); }
      int key = i * 64 + j * 8 + k;
      tbl0h3f[key] = "(" + to_string(foundCode) + ", " + pairListLit(orbs[foundIdx].folds) + ")";
    }
    fprintf(stderr, "U-S39 B3: %d 1h1f orbits + %zu 0h3f orbits = %zu total\n",
            n1h1fOrbs, orbs.size() - n1h1fOrbs, orbs.size());

    vector<int> hubs; for (int p = 21; p < 39; p++) hubs.push_back(p);
    int shardNo = 0, curNodes = 0;
    long long totB3 = 0;
    string curBody, wraps;
    auto flushB3 = [&]() {
      if (curBody.empty()) return;
      char mod[64], fn[512];
      snprintf(mod, sizeof mod, "CertsB3_%02d", shardNo);
      snprintf(fn, sizeof fn, "%s/%s.lean", outdir.c_str(), mod);
      string out =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.Defs\n\n"
        "/-!\n# Certificates for `SingleHub39` (`b₃ = 1`), shard " + string(mod) + "\n\n"
        "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsB3\n\n"
        "open Completion MergedChart SingleHub39.Defs\n\n";
      out += curBody;
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsB3\n";
      writeFile(fn, out);
      fprintf(stderr, "U-S39 %s: %d nodes\n", mod, curNodes);
      curBody.clear(); curNodes = 0; shardNo++;
    };
    auto addB3Block = [&](const string& blk, int bnc) {
      if (curNodes > 0 && curNodes + bnc > 40000) flushB3();
      curBody += blk; curNodes += bnc; totB3 += bnc;
      if (curNodes >= 35000) flushB3();
    };
    for (size_t idx = 0; idx < orbs.size(); idx++) {
      vector<pair<int, int>> E;
      assert(buildMergedChart(39, {}, orbs[idx].hor, orbs[idx].folds, E));
      string initExpr = "(init 39 (MergedChart.E [] " + pairListLit(orbs[idx].hor) + " " +
                        pairListLit(orbs[idx].folds) + ") mcl 0 0)";
      emitHubCoverSharded(wraps, "ref_b3_" + to_string(idx), 39, E, 21, initExpr, "s39RimM", hubs, addB3Block);
    }
    flushB3();
    grandTotal += totB3;

    // Assembly CertsB3.lean
    {
      string out;
      for (int k = 0; k < shardNo; k++) {
        char buf[128]; snprintf(buf, sizeof buf, "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsB3_%02d\n", k);
        out += buf;
      }
      out += "\n/-!\n# Assembly of `SingleHub39` (`b₃ = 1`) certificates\n\n"
             "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
             "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsB3\n\n"
             "open Completion MergedChart SingleHub39.Defs\n\n";
      out += wraps;
      out += "def orbitsB3 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [\n";
      for (size_t k = 0; k < orbs.size(); k++) {
        out += "  (" + pairListLit(orbs[k].hor) + ", " + pairListLit(orbs[k].folds) + ")";
        out += (k + 1 < orbs.size() ? ",\n" : "]\n\n");
      }
      out += "theorem refuted_b3 (o : List (ℕ × ℕ) × List (ℕ × ℕ)) (ho : o ∈ orbitsB3)\n"
             "    (p D : ℕ) (hp : p ∈ s39RimM) :\n"
             "    Refuted 39 [(p, D)] (init 39 (MergedChart.E [] o.1 o.2) mcl 0 0) := by\n"
             "  simp only [orbitsB3, List.mem_cons, List.not_mem_nil, or_false] at ho\n"
             "  rcases ho with";
      for (size_t k = 0; k < orbs.size(); k++) out += (k == 0 ? " rfl" : " | rfl");
      out += "\n  exacts [\n";
      for (size_t k = 0; k < orbs.size(); k++)
        out += "    ref_b3_" + to_string(k) + " p D hp" + (k + 1 < orbs.size() ? ",\n" : "]\n\n");
      out += "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsB3\n";
      writeFile(outdir + "/CertsB3.lean", out);
    }

    // NormalizeB3.lean
    {
      string nout =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsB3\n\n"
        "/-!\n# Orbit normalization tables for `SingleHub39` (`b₃ = 1`)\n\n"
        "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeB3\n\n"
        "open MergedChart MixedHub43.Defs SingleHub39.Defs SingleHub39.CertsB3\n\n";
      nout += "def lookupB3_1h1f (a b fi : ℕ) : ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)) :=\n";
      emitTwoLevelMatch(nout, "((a - 10) * 16 + (b - 10)) * 8 + fi", tbl1h1f, "(0, ([], []))", 64);
      nout += "\n"
              "theorem lookupB3_1h1f_ok : ∀ a ∈ mparents, ∀ b ∈ mparents, a < b → ∀ fi ∈ List.range 8,\n"
              "    let f := validMFolds.getD fi (11, 12)\n"
              "    mIsFeas [] [(a, b)] [f] = true →\n"
              "    let r := lookupB3_1h1f a b fi\n"
              "    r.2 ∈ orbitsB3 ∧ mapsEdgeSet (mAut r.1) r.2.1 [(a, b)] = true ∧\n"
              "    mapsEdgeSet (mAut r.1) r.2.2 [f] = true := by decide +kernel\n\n";
      nout += "def lookupB3_0h3f (i j k : ℕ) : ℕ × List (ℕ × ℕ) :=\n  match i * 64 + j * 8 + k with\n";
      for (auto& [key, val] : tbl0h3f) nout += "  | " + to_string(key) + " => " + val + "\n";
      nout += "  | _ => (0, [])\n\n"
              "theorem lookupB3_0h3f_ok : ∀ i ∈ List.range 8, ∀ j ∈ List.range 8, ∀ k ∈ List.range 8,\n"
              "    i < j → j < k →\n"
              "    let f₁ := validMFolds.getD i (11, 12); let f₂ := validMFolds.getD j (11, 12); let f₃ := validMFolds.getD k (11, 12)\n"
              "    mIsFeas [] [] [f₁, f₂, f₃] = true →\n"
              "    let r := lookupB3_0h3f i j k\n"
              "    ([], r.2) ∈ orbitsB3 ∧ mapsEdgeSet (mAut r.1) r.2 [f₁, f₂, f₃] = true := by decide +kernel\n\n"
              "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeB3\n";
      writeFile(outdir + "/NormalizeB3.lean", nout);
    }
    fprintf(stderr, "U-S39 B3 TOTAL: %lld nodes (%d shards)\n", totB3, shardNo);
  }

  // ==================== 3. CertsTight & NormalizeTight (3h1f on TreeChart) ====================
  {
    vector<pair<int, int>> eligTree, eligNoAB, eligNo18_20, eligC;
    for (int a = 10; a < 22; a++) for (int b = a + 1; b < 22; b++) {
      if (ancOf(a) != ancOf(b) || ancOf(a) == 3) {
        eligTree.push_back({a, b});
        if (ancOf(a) == 3 || ancOf(b) == 3) {
          eligNoAB.push_back({a, b});
          if (!(ancOf(a) != 3 && (b == 18 || b == 20))) eligNo18_20.push_back({a, b});
        }
        if (ancOf(a) == 3 && ancOf(b) == 3) eligC.push_back({a, b});
      }
    }
    assert(eligTree.size() == 54 && eligNoAB.size() == 38 && eligNo18_20.size() == 22 && eligC.size() == 6);

    vector<pair<int, int>> f1 = {{18, 20}};
    vector<int> stab1f;
    for (int c = 0; c < 1024; c++) if (mapEdgeT(c, {18, 20}) == make_pair(18, 20)) stab1f.push_back(c);
    assert(stab1f.size() == 256);

    vector<vector<pair<int, int>>> orbs3h1f;
    auto findOrAdd3h1f = [&](vector<pair<int, int>> hs, int& codeOut) -> int {
      sort(hs.begin(), hs.end());
      for (size_t idx = 0; idx < orbs3h1f.size(); idx++)
        for (int c : stab1f)
          if (mapListT(c, orbs3h1f[idx]) == hs) { codeOut = c; return (int)idx; }
      codeOut = 0;
      orbs3h1f.push_back(hs);
      return (int)orbs3h1f.size() - 1;
    };

    map<int, string> tblAB, tblAC18, tblAC19, tblC;
    for (size_t i = 0; i < eligTree.size(); i++) for (size_t j = i + 1; j < eligTree.size(); j++) {
      if (eligTree[i] == make_pair(10, 14) || eligTree[j] == make_pair(10, 14)) continue;
      vector<pair<int, int>> hs = {{10, 14}, eligTree[i], eligTree[j]};
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(39, {}, hs, f1, E, br)) continue;
      int code = 0; int idx = findOrAdd3h1f(hs, code);
      tblAB[(int)(i * 64 + j)] = "(" + to_string(code) + ", " + pairListLit(orbs3h1f[idx]) + ")";
    }
    for (size_t i = 0; i < eligNoAB.size(); i++) for (size_t j = i + 1; j < eligNoAB.size(); j++) {
      if (eligNoAB[i] == make_pair(10, 18) || eligNoAB[j] == make_pair(10, 18)) continue;
      vector<pair<int, int>> hs = {{10, 18}, eligNoAB[i], eligNoAB[j]};
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(39, {}, hs, f1, E, br)) continue;
      int code = 0; int idx = findOrAdd3h1f(hs, code);
      tblAC18[(int)(i * 64 + j)] = "(" + to_string(code) + ", " + pairListLit(orbs3h1f[idx]) + ")";
    }
    for (size_t i = 0; i < eligNo18_20.size(); i++) for (size_t j = i + 1; j < eligNo18_20.size(); j++) {
      if (eligNo18_20[i] == make_pair(10, 19) || eligNo18_20[j] == make_pair(10, 19)) continue;
      vector<pair<int, int>> hs = {{10, 19}, eligNo18_20[i], eligNo18_20[j]};
      vector<pair<int, int>> E; vector<int> br;
      if (!buildTreeChart(39, {}, hs, f1, E, br)) continue;
      int code = 0; int idx = findOrAdd3h1f(hs, code);
      tblAC19[(int)(i * 32 + j)] = "(" + to_string(code) + ", " + pairListLit(orbs3h1f[idx]) + ")";
    }
    for (size_t i = 0; i < eligC.size(); i++)
      for (size_t j = i + 1; j < eligC.size(); j++)
        for (size_t k = j + 1; k < eligC.size(); k++) {
          vector<pair<int, int>> hs = {eligC[i], eligC[j], eligC[k]};
          vector<pair<int, int>> E; vector<int> br;
          if (!buildTreeChart(39, {}, hs, f1, E, br)) continue;
          int code = 0; int idx = findOrAdd3h1f(hs, code);
          tblC[(int)(i * 36 + j * 6 + k)] = "(" + to_string(code) + ", " + pairListLit(orbs3h1f[idx]) + ")";
        }

    struct TightEntry { vector<pair<int, int>> hor; string certStr; };
    struct CutEntry { vector<pair<int, int>> hor; string tag; string blk; };
    vector<TightEntry> ent3h1f;
    vector<CutEntry> cut3h1f;
    long long n3h1f = 0;
    for (size_t idx = 0; idx < orbs3h1f.size(); idx++) {
      auto& hs = orbs3h1f[idx];
      vector<pair<int, int>> E; vector<int> br;
      assert(buildTreeChart(39, {}, hs, f1, E, br));
      U hmask = 0; for (int v = 22; v < 39; v++) if (br[v] == 3) hmask |= bit(v);
      int nc = 0;
      int rt = solveUniversalChart(39, E, 22, 0, 0, {}, hmask, nc);
      if (pieces.empty()) {
        string cs; emitTerm(cs, rt);
        ent3h1f.push_back({hs, cs});
      } else {
        string tag = "cut3h1f_" + to_string(idx), blk;
        string hsLit = pairListLit(hs);
        emitUniversalBlock(blk, tag, 39, "(init 39 (TreeChart.E [] " + hsLit + " [(18, 20)]) cl 0 0)",
                           "(branchRim 39 [] " + hsLit + " [(18, 20)] 3)", rt, false, 0);
        cut3h1f.push_back({hs, tag, blk});
      }
      n3h1f += nc;
    }
    grandTotal += n3h1f;
    fprintf(stderr, "U-S39 Tight: %zu 3h1f (%zu cut, %lld nodes)\n", orbs3h1f.size(), cut3h1f.size(), n3h1f);

    // Emit CertsTight.lean
    {
      string out =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.Defs\n\n"
        "/-!\n# Certificates for `SingleHub39` (`FarTight`: `3h1f`)\n\n"
        "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsTight\n\n"
        "open Completion TreeChart SingleHub40.Defs SingleHub39.Defs\n\n"
        "private noncomputable def checkTight39 (entry : List (ℕ × ℕ) × Cert) : Bool :=\n"
        "  let st := init 39 (TreeChart.E [] entry.1 [(18, 20)]) cl 0 0\n"
        "  check 39 [] [] entry.2 st.1 st.2.1 st.2.2 &&\n"
        "  (branchRim 39 [] entry.1 [(18, 20)] 3).all fun p => !mentions entry.2 p\n\n";
      for (auto& ce : cut3h1f) out += ce.blk;
      int chunkSz = 50;
      int nCh = ((int)ent3h1f.size() + chunkSz - 1) / chunkSz;
      for (int ci = 0; ci < nCh; ci++) {
        int lo = ci * chunkSz, hi = min((int)ent3h1f.size(), lo + chunkSz);
        out += "private def t3h1fCh" + to_string(ci) + " : List (List (ℕ × ℕ) × Cert) := [\n";
        for (int k = lo; k < hi; k++)
          out += "  (" + pairListLit(ent3h1f[k].hor) + ", " + ent3h1f[k].certStr + ")" +
                 (k + 1 < hi ? ",\n" : "]\n\n");
        out += "def t3h1fCh" + to_string(ci) + "Orbits : List (List (ℕ × ℕ)) := [\n";
        for (int k = lo; k < hi; k++)
          out += "  " + pairListLit(ent3h1f[k].hor) + (k + 1 < hi ? ",\n" : "]\n\n");
        out += "private theorem t3h1fCh" + to_string(ci) + "Orbits_eq : t3h1fCh" + to_string(ci) +
               "Orbits = t3h1fCh" + to_string(ci) + ".map Prod.fst := rfl\n";
        out += "private theorem t3h1fCh" + to_string(ci) + "_ok :\n"
               "    (t3h1fCh" + to_string(ci) + ".all checkTight39) = true := by decide +kernel\n\n";
      }
      out += "def orbitsT3h1f : List (List (ℕ × ℕ)) :=\n  ";
      for (size_t k = 0; k < cut3h1f.size(); k++) out += pairListLit(cut3h1f[k].hor) + " :: ";
      if (!cut3h1f.empty()) out += "(";
      for (int ci = 0; ci < nCh; ci++)
        out += (ci ? " ++ " : "") + string("t3h1fCh") + to_string(ci) + "Orbits";
      if (!cut3h1f.empty()) out += ")";
      out += "\n\n"
             "theorem refuted_t3h1f (hor : List (ℕ × ℕ)) (ho : hor ∈ orbitsT3h1f)\n"
             "    (p D : ℕ) (hp : p ∈ branchRim 39 [] hor [(18, 20)] 3) :\n"
             "    Refuted 39 [(p, D)] (init 39 (TreeChart.E [] hor [(18, 20)]) cl 0 0) := by\n";
      string pat = "h0";
      for (int ci = 1; ci < nCh; ci++) pat = "(" + pat + " | h" + to_string(ci) + ")";
      if (!cut3h1f.empty()) {
        out += "  simp only [orbitsT3h1f, List.mem_cons] at ho\n"
               "  rcases ho with";
        for (size_t k = 0; k < cut3h1f.size(); k++) out += (k ? " | rfl" : " rfl");
        out += " | hbulk\n";
        for (size_t k = 0; k < cut3h1f.size(); k++)
          out += "  · exact " + cut3h1f[k].tag + " p D hp\n";
        out += "  have hfind : ∃ c, checkTight39 (hor, c) = true := by\n";
        if (nCh == 1) {
          out += "    rw [t3h1fCh0Orbits_eq, List.mem_map] at hbulk\n"
                 "    obtain ⟨⟨h', c⟩, hmem, rfl⟩ := hbulk\n"
                 "    exact ⟨c, List.all_eq_true.mp t3h1fCh0_ok _ hmem⟩\n";
        } else {
          out += "    simp only [List.mem_append] at hbulk\n"
                 "    rcases hbulk with " + pat + "\n";
          for (int ci = 0; ci < nCh; ci++)
            out += "    · rw [t3h1fCh" + to_string(ci) + "Orbits_eq, List.mem_map] at h" + to_string(ci) + "\n"
                   "      obtain ⟨⟨h', c⟩, hmem, rfl⟩ := h" + to_string(ci) + "\n"
                   "      exact ⟨c, List.all_eq_true.mp t3h1fCh" + to_string(ci) + "_ok _ hmem⟩\n";
        }
      } else {
        out += "  have hfind : ∃ c, checkTight39 (hor, c) = true := by\n";
        if (nCh == 1) {
          out += "    simp only [orbitsT3h1f] at ho\n"
                 "    rw [t3h1fCh0Orbits_eq, List.mem_map] at ho\n"
                 "    obtain ⟨⟨h', c⟩, hmem, rfl⟩ := ho\n"
                 "    exact ⟨c, List.all_eq_true.mp t3h1fCh0_ok _ hmem⟩\n";
        } else {
          out += "    simp only [orbitsT3h1f, List.mem_append] at ho\n"
                 "    rcases ho with " + pat + "\n";
          for (int ci = 0; ci < nCh; ci++)
            out += "    · rw [t3h1fCh" + to_string(ci) + "Orbits_eq, List.mem_map] at h" + to_string(ci) + "\n"
                   "      obtain ⟨⟨h', c⟩, hmem, rfl⟩ := h" + to_string(ci) + "\n"
                   "      exact ⟨c, List.all_eq_true.mp t3h1fCh" + to_string(ci) + "_ok _ hmem⟩\n";
        }
      }
      out += "  obtain ⟨c, hc⟩ := hfind\n"
             "  dsimp only [checkTight39, init] at hc\n"
             "  simp only [Bool.and_eq_true] at hc\n"
             "  have hnm : mentions c p = false := by simpa using List.all_eq_true.mp hc.2 p hp\n"
             "  exact check_sound (R := []) refuted_nil c _ _ _ (check_one_of_nil _ _ _ hnm hc.1)\n\n"
             "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsTight\n";
      writeFile(outdir + "/CertsTight.lean", out);
    }

    // Emit NormalizeTight.lean
    {
      string nout =
        "import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.CertsTight\n\n"
        "/-!\n# Orbit normalization tables for `SingleHub39` (`FarTight`: `3h1f`)\n\n"
        "Generated by `certgen.cpp U-S39`; do not edit by hand.\n-/\n\n"
        "namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeTight\n\n"
        "open RootedTree TreeChart MixedHub43.Defs SingleHub40.Defs SingleHub39.CertsTight\n\n";

      // Anchor normalizers preserving {18, 20} inside fullAut (code < 1024)
      nout += "def normAB (a b : ℕ) : ℕ :=\n  match a * 32 + b with\n";
      for (auto [a, b] : eligTree) if (ancOf(a) != 3 && ancOf(b) != 3) {
        int fc = -1;
        for (int c : stab1f) if (mapEdgeT(c, {10, 14}) == make_pair(a, b)) { fc = c; break; }
        assert(fc >= 0);
        nout += "  | " + to_string(a * 32 + b) + " => " + to_string(fc) + "\n";
      }
      nout += "  | _ => 0\n\n"
              "theorem normAB_ok : ∀ e ∈ eligHorTree, anc e.1 ≠ 3 → anc e.2 ≠ 3 →\n"
              "    normAB e.1 e.2 < 1024 ∧ normEdge (fullAut (normAB e.1 e.2)) (18, 20) = (18, 20) ∧\n"
              "    normEdge (fullAut (normAB e.1 e.2)) (10, 14) = e := by decide +kernel\n\n";

      nout += "def normAC18 (a b : ℕ) : ℕ :=\n  match a * 32 + b with\n";
      for (auto [a, b] : eligNoAB) if (ancOf(a) != 3 && (b == 18 || b == 20)) {
        int fc = -1;
        for (int c : stab1f) if (mapEdgeT(c, {10, 18}) == make_pair(a, b)) { fc = c; break; }
        assert(fc >= 0);
        nout += "  | " + to_string(a * 32 + b) + " => " + to_string(fc) + "\n";
      }
      nout += "  | _ => 0\n\n"
              "theorem normAC18_ok : ∀ e ∈ eligHorNoAB, anc e.1 ≠ 3 → (e.2 = 18 ∨ e.2 = 20) →\n"
              "    normAC18 e.1 e.2 < 1024 ∧ normEdge (fullAut (normAC18 e.1 e.2)) (18, 20) = (18, 20) ∧\n"
              "    normEdge (fullAut (normAC18 e.1 e.2)) (10, 18) = e := by decide +kernel\n\n";

      nout += "def normAC19 (a b : ℕ) : ℕ :=\n  match a * 32 + b with\n";
      for (auto [a, b] : eligNo18_20) if (ancOf(a) != 3 && (b == 19 || b == 21)) {
        int fc = -1;
        for (int c : stab1f) if (mapEdgeT(c, {10, 19}) == make_pair(a, b)) { fc = c; break; }
        assert(fc >= 0);
        nout += "  | " + to_string(a * 32 + b) + " => " + to_string(fc) + "\n";
      }
      nout += "  | _ => 0\n\n"
              "theorem normAC19_ok : ∀ e ∈ eligHorNo18_20, anc e.1 ≠ 3 → (e.2 = 19 ∨ e.2 = 21) →\n"
              "    normAC19 e.1 e.2 < 1024 ∧ normEdge (fullAut (normAC19 e.1 e.2)) (18, 20) = (18, 20) ∧\n"
              "    normEdge (fullAut (normAC19 e.1 e.2)) (10, 19) = e := by decide +kernel\n\n";

      // AB lookup (54 edges, 3 chunks of 18)
      nout += "def lookup3h1f_AB (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n";
      emitTwoLevelMatch(nout, "i * 64 + j", tblAB, "(0, [])", 64);
      nout += "\n";
      for (int c = 0; c < 3; c++) {
        int lo = c * 18, hi = (c + 1) * 18;
        nout += "private theorem lookup3h1f_AB_ok_" + to_string(c) + " :\n"
                "    ∀ i ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "), ∀ j ∈ List.range 54,\n"
                "    let e₁ := eligHorTree.getD i (10, 14); let e₂ := eligHorTree.getD j (10, 14)\n"
                "    ((i < j ∧ e₁ ≠ (10, 14)) ∧ (e₂ ≠ (10, 14) ∧ isFeas [] [(10, 14), e₁, e₂] [(18, 20)] = true)) →\n"
                "    let r := lookup3h1f_AB i j\n"
                "    (r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20)) ∧\n"
                "    (r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 14), e₁, e₂] = true) := by decide +kernel\n\n";
      }
      nout += "theorem lookup3h1f_AB_ok {i j : ℕ} (hi : i < 54) (hj : j < 54) (hij : i < j)\n"
              "    (h1 : eligHorTree.getD i (10, 14) ≠ (10, 14)) (h2 : eligHorTree.getD j (10, 14) ≠ (10, 14))\n"
              "    (hf : isFeas [] [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)] [(18, 20)] = true) :\n"
              "    let r := lookup3h1f_AB i j\n"
              "    r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20) ∧\n"
              "    r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)] = true := by\n"
              "  have hp : ((i < j ∧ eligHorTree.getD i (10, 14) ≠ (10, 14)) ∧\n"
              "      (eligHorTree.getD j (10, 14) ≠ (10, 14) ∧ isFeas [] [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)] [(18, 20)] = true)) :=\n"
              "    ⟨⟨hij, h1⟩, ⟨h2, hf⟩⟩\n"
              "  have hres : (let r := lookup3h1f_AB i j; (r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20)) ∧\n"
              "      (r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 14), eligHorTree.getD i (10, 14), eligHorTree.getD j (10, 14)] = true)) := by\n"
              "    by_cases h0 : i < 18\n"
              "    · exact lookup3h1f_AB_ok_0 i (List.mem_map.mpr ⟨i, List.mem_range.mpr h0, by omega⟩) j (List.mem_range.mpr hj) hp\n"
              "    · by_cases h1' : i < 36\n"
              "      · exact lookup3h1f_AB_ok_1 i (List.mem_map.mpr ⟨i - 18, List.mem_range.mpr (by omega), by omega⟩) j (List.mem_range.mpr hj) hp\n"
              "      · exact lookup3h1f_AB_ok_2 i (List.mem_map.mpr ⟨i - 36, List.mem_range.mpr (by omega), by omega⟩) j (List.mem_range.mpr hj) hp\n"
              "  exact ⟨hres.1.1, hres.1.2, hres.2.1, hres.2.2⟩\n\n";

      // AC18 lookup (38 edges, 2 chunks of 19)
      nout += "def lookup3h1f_AC18 (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n";
      emitTwoLevelMatch(nout, "i * 64 + j", tblAC18, "(0, [])", 64);
      nout += "\n";
      for (int c = 0; c < 2; c++) {
        int lo = c * 19, hi = (c + 1) * 19;
        nout += "private theorem lookup3h1f_AC18_ok_" + to_string(c) + " :\n"
                "    ∀ i ∈ (List.range " + to_string(hi - lo) + ").map (· + " + to_string(lo) + "), ∀ j ∈ List.range 38,\n"
                "    let e₁ := eligHorNoAB.getD i (10, 18); let e₂ := eligHorNoAB.getD j (10, 18)\n"
                "    ((i < j ∧ e₁ ≠ (10, 18)) ∧ (e₂ ≠ (10, 18) ∧ isFeas [] [(10, 18), e₁, e₂] [(18, 20)] = true)) →\n"
                "    let r := lookup3h1f_AC18 i j\n"
                "    (r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20)) ∧\n"
                "    (r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 18), e₁, e₂] = true) := by decide +kernel\n\n";
      }
      nout += "theorem lookup3h1f_AC18_ok {i j : ℕ} (hi : i < 38) (hj : j < 38) (hij : i < j)\n"
              "    (h1 : eligHorNoAB.getD i (10, 18) ≠ (10, 18)) (h2 : eligHorNoAB.getD j (10, 18) ≠ (10, 18))\n"
              "    (hf : isFeas [] [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)] [(18, 20)] = true) :\n"
              "    let r := lookup3h1f_AC18 i j\n"
              "    r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20) ∧\n"
              "    r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)] = true := by\n"
              "  have hp : ((i < j ∧ eligHorNoAB.getD i (10, 18) ≠ (10, 18)) ∧\n"
              "      (eligHorNoAB.getD j (10, 18) ≠ (10, 18) ∧ isFeas [] [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)] [(18, 20)] = true)) :=\n"
              "    ⟨⟨hij, h1⟩, ⟨h2, hf⟩⟩\n"
              "  have hres : (let r := lookup3h1f_AC18 i j; (r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20)) ∧\n"
              "      (r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 18), eligHorNoAB.getD i (10, 18), eligHorNoAB.getD j (10, 18)] = true)) := by\n"
              "    by_cases h0 : i < 19\n"
              "    · exact lookup3h1f_AC18_ok_0 i (List.mem_map.mpr ⟨i, List.mem_range.mpr h0, by omega⟩) j (List.mem_range.mpr hj) hp\n"
              "    · exact lookup3h1f_AC18_ok_1 i (List.mem_map.mpr ⟨i - 19, List.mem_range.mpr (by omega), by omega⟩) j (List.mem_range.mpr hj) hp\n"
              "  exact ⟨hres.1.1, hres.1.2, hres.2.1, hres.2.2⟩\n\n";

      // AC19 lookup (22 edges, 1 chunk!)
      nout += "def lookup3h1f_AC19 (i j : ℕ) : ℕ × List (ℕ × ℕ) :=\n";
      emitTwoLevelMatch(nout, "i * 32 + j", tblAC19, "(0, [])", 32);
      nout += "\n"
              "private theorem lookup3h1f_AC19_ok_raw : ∀ i ∈ List.range 22, ∀ j ∈ List.range 22,\n"
              "    let e₁ := eligHorNo18_20.getD i (10, 19); let e₂ := eligHorNo18_20.getD j (10, 19)\n"
              "    ((i < j ∧ e₁ ≠ (10, 19)) ∧ (e₂ ≠ (10, 19) ∧ isFeas [] [(10, 19), e₁, e₂] [(18, 20)] = true)) →\n"
              "    let r := lookup3h1f_AC19 i j\n"
              "    (r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20)) ∧\n"
              "    (r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 19), e₁, e₂] = true) := by decide +kernel\n\n"
              "theorem lookup3h1f_AC19_ok {i j : ℕ} (hi : i < 22) (hj : j < 22) (hij : i < j)\n"
              "    (h1 : eligHorNo18_20.getD i (10, 19) ≠ (10, 19)) (h2 : eligHorNo18_20.getD j (10, 19) ≠ (10, 19))\n"
              "    (hf : isFeas [] [(10, 19), eligHorNo18_20.getD i (10, 19), eligHorNo18_20.getD j (10, 19)] [(18, 20)] = true) :\n"
              "    let r := lookup3h1f_AC19 i j\n"
              "    r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20) ∧\n"
              "    r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [(10, 19), eligHorNo18_20.getD i (10, 19), eligHorNo18_20.getD j (10, 19)] = true := by\n"
              "  have hres := lookup3h1f_AC19_ok_raw i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) ⟨⟨hij, h1⟩, ⟨h2, hf⟩⟩\n"
              "  exact ⟨hres.1.1, hres.1.2, hres.2.1, hres.2.2⟩\n\n";

      // C lookup (6 edges, all triples)
      nout += "def lookup3h1f_C (i j k : ℕ) : ℕ × List (ℕ × ℕ) :=\n  match i * 36 + j * 6 + k with\n";
      for (auto& [key, val] : tblC) nout += "  | " + to_string(key) + " => " + val + "\n";
      nout += "  | _ => (0, [])\n\n"
              "theorem lookup3h1f_C_ok : ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, ∀ k ∈ List.range 6,\n"
              "    i < j → j < k →\n"
              "    let e₁ := eligHorC.getD i (18, 19); let e₂ := eligHorC.getD j (18, 19); let e₃ := eligHorC.getD k (18, 19)\n"
              "    isFeas [] [e₁, e₂, e₃] [(18, 20)] = true →\n"
              "    let r := lookup3h1f_C i j k\n"
              "    r.1 < 1024 ∧ normEdge (fullAut r.1) (18, 20) = (18, 20) ∧\n"
              "    r.2 ∈ orbitsT3h1f ∧ mapsEdgeSet (fullAut r.1) r.2 [e₁, e₂, e₃] = true := by decide +kernel\n\n"
              "end MathProofs.ErdosGyarfas.DiameterFour.SingleHub39.NormalizeTight\n";
      writeFile(outdir + "/NormalizeTight.lean", nout);
    }
  }
  fprintf(stderr, "U-S39 GRAND TOTAL: %lld nodes\n", grandTotal);
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: certgen CHART OUTDIR [ROWS_PER_FILE] [PIECE_LIMIT] [VARIANTS]\n"); return 2; }
  string chartName = argv[1], outdir = argv[2];
  if (chartName == "U-S41Hex") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUS41Hex(outdir); return 0; }
  if (chartName == "U-S41H") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUS41H(outdir); return 0; }
  if (chartName == "U-M45") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUM45(outdir); return 0; }
  if (chartName == "U-T42") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUT42(outdir); return 0; }
  if (chartName == "U-M43") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUM43(outdir); return 0; }
  if (chartName == "U-M41") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUM41(outdir); return 0; }
  if (chartName == "U-TAdj") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUTAdj(outdir); return 0; }
  if (chartName == "U-DD15") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUDD15(outdir); return 0; }
  if (chartName == "U-DD17") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUDD17(outdir); return 0; }
  if (chartName == "U-S40") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUS40(outdir); return 0; }
  if (chartName == "U-S39") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUS39(outdir); return 0; }
  int rowsPerFile = argc > 3 ? atoi(argv[3]) : 16;
  limit = argc > 4 ? atoi(argv[4]) : 4000;
  variants = argc > 5 ? atoi(argv[5]) : 16;
  Chart C;
  if (chartName == "T44a" || chartName == "A") C = chartT44a();
  else C = chartByName(chartName);
  N = C.n; FULL = (N == 64) ? ~0ULL : bit(N) - 1;
  // chart state and distances
  State S0; memset(&S0, 0, sizeof S0);
  for (auto [a, b] : C.E) addE(S0, a, b);
  for (int i : C.closed) S0.S |= bit(i);
  vector<vector<int>> d(N, vector<int>(N, 99));
  for (int s = 0; s < N; s++) {
    d[s][s] = 0; deque<int> q{s};
    while (!q.empty()) { int x = q.front(); q.pop_front(); for (U z = S0.P[x]; z;) { int y = take(z); if (d[s][y] == 99) { d[s][y] = d[s][x] + 1; q.push_back(y); } } }
  }
  vector<int> open; for (int i = 0; i < N; i++) if (!(S0.S & bit(i))) open.push_back(i);
  {
    // children of a vertex: its neighbours farther from 0, in label order
    auto kids = [&](int v) { vector<int> k; for (U z = S0.P[v]; z;) { int w = take(z); if (d[0][w] == d[0][v] + 1) k.push_back(w); } return k; };
    function<bool(int, int, vector<int>&)> match = [&](int a, int b, vector<int>& m) {
      m[a] = b; m[b] = a;
      vector<int> ka = kids(a), kb = kids(b);
      if (ka.size() != kb.size()) return false;
      for (size_t t = 0; t < ka.size(); t++) if (!match(ka[t], kb[t], m)) return false;
      return true;
    };
    for (int a = 1; a < N; a++) for (int b = a + 1; b < N; b++) {
      if (d[0][a] != d[0][b]) continue;
      vector<int> m(N); iota(m.begin(), m.end(), 0);
      if (!match(a, b, m)) continue;
      bool ok = true;  // m must be an involution preserving the edges and the closed set
      for (int i = 0; i < N && ok; i++) { if (m[m[i]] != i) ok = false; if (((S0.S >> i) & 1) != ((S0.S >> m[i]) & 1)) ok = false; for (int j = 0; j < N && ok; j++) if (((S0.P[i] >> j) & 1) != ((S0.P[m[i]] >> m[j]) & 1)) ok = false; }
      if (ok) autGens.push_back(m);
    }
    fprintf(stderr, "chart automorphism generators: %zu\n", autGens.size());
  }
  // pairs of open vertices closing a C4 / C8 inside the chart
  for (int i = 0; i < N; i++) delta[i] = 3;
  vector<pair<pair<int, int>, vector<int>>> unsafe;
  for (size_t a = 0; a < open.size(); a++) for (size_t b = a + 1; b < open.size(); b++) {
    vector<int> cyc; if (cycleWith(S0, open[a], open[b], cyc)) unsafe.push_back({{open[a], open[b]}, cyc});
  }
  State S1 = S0; for (auto& e : unsafe) addA(S1, e.first.first, e.first.second);
  // diameter clauses: chart-far pairs whose distances to the open vertices sum to at least 3
  for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (d[u][v] > 4) {
    int a = 99, b = 99; for (int r : open) { a = min(a, d[u][r]); b = min(b, d[v][r]); }
    if (a + b < 3) continue;
    Clause cl{u, v, {}};
    for (size_t x = 0; x < open.size(); x++) for (size_t y = x + 1; y < open.size(); y++) {
      int i = open[x], j = open[y];
      if (!(S1.A[i] & bit(j)) && (d[u][i] + d[v][j] <= 3 || d[u][j] + d[v][i] <= 3)) cl.pr.push_back({i, j});
    }
    clauses.push_back(cl);
  }
  if (C.singleHub && !C.hubs.empty()) { fprintf(stderr, "HUBS:"); for (int h : C.hubs) fprintf(stderr, " %d", h); fprintf(stderr, "\n"); }
  if (getenv("PRINT_E")) { fprintf(stderr, "E:"); for (auto [a, b] : C.E) fprintf(stderr, " (%d, %d),", a, b); fprintf(stderr, "\n"); }
  fprintf(stderr, "chart %s: n %d, %zu edges, %zu closed, %zu rows, %zu unsafe pairs, %zu clauses\n",
          C.name.c_str(), N, C.E.size(), C.closed.size(), C.rows.size(), unsafe.size(), clauses.size());
  // rows
  long long totalNodes = 0; int fileNo = 0;
  string file; int rowsInFile = 0; vector<string> rowNames; vector<string> fileNames;
  auto flush = [&]() {
    if (file.empty()) return;
    char fn[512]; snprintf(fn, sizeof fn, "%s/Rows%02d.lean", outdir.c_str(), fileNo); fileNames.push_back(fn);
    FILE* f = fopen(fn, "w");
    fprintf(f, "import %s\n\n", C.data.c_str());
    fprintf(f, "/-!\n# Certificates for `%s`, file %02d\n\nGenerated by\n`research/eg-diameter-four-hubs/lean-certificate/certgen.cpp`;\ndo not edit by hand. The certificates are untrusted data: the kernel checks every row\nthrough `Completion.check_sound`.\n-/\n\n", C.ns.c_str(), fileNo);
    fprintf(f, "namespace %s\n\nopen MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n", C.ns.c_str());
    fputs(file.c_str(), f);
    fprintf(f, "end %s\n", C.ns.c_str());
    fclose(f); file.clear(); rowsInFile = 0; fileNo++;
  };
  // With SHARE_DEGREES set, the rows of one hub of a single-hub chart are emitted together. A
  // certificate that never mentions the hub (no `sat` or `deg` node at its label) does not
  // depend on the degree of the hub (`Completion.check_hub_degree`): it is defined and kernel-
  // checked once, and every degree that shares it refers to that check.
  struct RowOut {
    string rn, exs, args, cert;
    int p = 0, npieces = 0;
    bool nm = true;  // some `sat` or `deg` node mentions the hub
    vector<string> pcert, pstate;
  };
  vector<RowOut> pending;
  const bool share = getenv("SHARE_DEGREES") != nullptr;
  auto emitSolo = [&](const RowOut& r) {
    for (int k = 0; k < r.npieces; k++) {
      file += "/-- Piece " + to_string(k) + " of row `" + r.rn + "`. -/\nnoncomputable def " + r.rn + "_c" + to_string(k) + " : Cert :=\n  " + r.pcert[k] + "\n\n";
      file += "theorem " + r.rn + "_p" + to_string(k) + " :\n    Refuted " + to_string(N) + " " + r.exs + "\n      " + r.pstate[k] + " :=\n";
      string rl = "[";
      for (int j = 0; j < k; j++) { if (j) rl += ", "; rl += r.pstate[j]; }
      rl += "]";
      string hr = "refuted_nil";
      for (int j = k - 1; j >= 0; j--) hr = "(refuted_cons " + r.rn + "_p" + to_string(j) + " " + hr + ")";
      file += "  check_sound (R := " + rl + ") " + hr + " " + r.rn + "_c" + to_string(k) + " _ _ _ (by decide +kernel)\n\n";
    }
    file += "/-- The certificate of row `" + r.rn + "`. -/\nnoncomputable def " + r.rn + "_c : Cert :=\n  " + r.cert + "\n\n";
    string rl = "[";
    for (int j = 0; j < r.npieces; j++) { if (j) rl += ", "; rl += r.pstate[j]; }
    rl += "]";
    string hr = "refuted_nil";
    for (int j = r.npieces - 1; j >= 0; j--) hr = "(refuted_cons " + r.rn + "_p" + to_string(j) + " " + hr + ")";
    file += "theorem " + r.rn + " : Refuted " + to_string(N) + " " + r.exs + " (init " + to_string(N) + " E cl" + r.args + ") :=\n";
    file += "  check_sound (R := " + rl + ") " + hr + " " + r.rn + "_c _ _ _ (by decide +kernel)\n\n";
  };
  auto stateRlk = [&](const RowOut& r, int j) {
    string t = "[";
    for (int q = 0; q < j; q++) { if (q) t += ", "; t += r.pstate[q]; }
    return t + "]";
  };
  const bool shareAny = getenv("SHARE_ALL_DEGREES") != nullptr;
  auto emitShared = [&]() {
    // With SHARE_ALL_DEGREES set, if any degree of this hub has a certificate that does not
    // mention the hub, the smallest such certificate refutes every degree of the hub at once
    // through `Completion.check_hub_degree`.
    if (shareAny && pending.size() >= 2) {
      int best = -1;
      size_t bestLen = ~size_t(0);
      for (size_t k = 0; k < pending.size(); k++) {
        if (!pending[k].nm) {
          size_t len = pending[k].cert.size();
          for (auto& pc : pending[k].pcert) len += pc.size();
          if (len < bestLen) { bestLen = len; best = (int)k; }
        }
      }
      if (best > 0) swap(pending[0], pending[best]);
    }
    vector<char> used(pending.size(), 0);
    for (size_t k0 = 0; k0 < pending.size(); k0++) {
      if (used[k0]) continue;
      const RowOut& rep = pending[k0];
      vector<size_t> grp;
      if (!rep.nm)
        for (size_t k = k0; k < pending.size(); k++)
          if (!used[k] && (shareAny || (!pending[k].nm && pending[k].cert == rep.cert &&
              pending[k].pcert == rep.pcert))) grp.push_back(k);
      if (grp.size() < 2) {
        emitSolo(rep);
        used[k0] = 1;
        rowsInFile++;
        if (rep.npieces > 0 || rowsInFile >= rowsPerFile) flush();
        continue;
      }
      for (size_t k : grp) used[k] = 1;
      string P = to_string(rep.p);
      string rl = "[";
      for (int k = 0; k < rep.npieces; k++) {
        file += "/-- Piece " + to_string(k) + " of row `" + rep.rn + "`. -/\nnoncomputable def " + rep.rn + "_c" + to_string(k) + " : Cert :=\n  " + rep.pcert[k] + "\n\n";
        string st = rep.pstate[k];
        file += "theorem " + rep.rn + "_p" + to_string(k) + "_check : check " + to_string(N) + " " + stateRlk(rep, k) + " " + rep.exs + " " + rep.rn + "_c" + to_string(k) + " " + st + ".1 " + st + ".2.1 " + st + ".2.2 = true := by decide +kernel\n";
        file += "theorem " + rep.rn + "_p" + to_string(k) + "_nm : mentions " + rep.rn + "_c" + to_string(k) + " " + P + " = false := by decide +kernel\n\n";
        if (k) rl += ", ";
        rl += st;
      }
      rl += "]";
      string init = "(init " + to_string(N) + " E cl" + rep.args + ")";
      file += "/-- The certificate of row `" + rep.rn + "`, shared by the hub of every degree that it does not distinguish. -/\nnoncomputable def " + rep.rn + "_c : Cert :=\n  " + rep.cert + "\n\n";
      file += "theorem " + rep.rn + "_check : check " + to_string(N) + " " + rl + " " + rep.exs + " " + rep.rn + "_c " + init + ".1 " + init + ".2.1 " + init + ".2.2 = true := by decide +kernel\n";
      file += "theorem " + rep.rn + "_nm : mentions " + rep.rn + "_c " + P + " = false := by decide +kernel\n\n";
      for (size_t k : grp) {
        const RowOut& r = pending[k];
        file += "/-- The rows `" + r.rn + "`: the certificate of `" + rep.rn + "`, which does not mention the hub. -/\n";
        string hr = "refuted_nil";
        for (int j = rep.npieces - 1; j >= 0; j--) hr = "(refuted_cons " + r.rn + "_p" + to_string(j) + " " + hr + ")";
        for (int j = 0; j < rep.npieces; j++) {
          string hrk = "refuted_nil";
          for (int q = j - 1; q >= 0; q--) hrk = "(refuted_cons " + r.rn + "_p" + to_string(q) + " " + hrk + ")";
          file += "theorem " + r.rn + "_p" + to_string(j) + " : Refuted " + to_string(N) + " " + r.exs + " " + rep.pstate[j] + " :=\n";
          file += "  check_sound (R := " + stateRlk(rep, j) + ") " + hrk + " " + rep.rn + "_c" + to_string(j) + " _ _ _ (check_hub_degree _ _ _ " + rep.rn + "_p" + to_string(j) + "_nm " + rep.rn + "_p" + to_string(j) + "_check)\n";
        }
        file += "theorem " + r.rn + " : Refuted " + to_string(N) + " " + r.exs + " (init " + to_string(N) + " E cl" + r.args + ") :=\n";
        file += "  check_sound (R := " + rl + ") " + hr + " " + rep.rn + "_c _ _ _ (check_hub_degree _ _ _ " + rep.rn + "_nm " + rep.rn + "_check)\n\n";
      }
      rowsInFile += (int)grp.size();
      if (rep.npieces > 0 || rowsInFile >= rowsPerFile) flush();
    }
  };
  const char* only = getenv("ONLY");  // e.g. ONLY=24,30 to emit a single row
  for (auto& ex : C.rows) {
    if (only) { string t; for (size_t k = 0; k < ex.size(); k++) { if (k) t += ","; t += to_string(ex[k].first); if (C.singleHub) t += "," + to_string(ex[k].second); } if (t != only) continue; }
    for (int i = 0; i < N; i++) delta[i] = 3;
    for (auto [u, dg] : ex) delta[u] = dg;
    State s = S0;
    { auto [a, b] = nonEdge(C, ex); addA(s, a, b); }
    pool.clear(); pieces.clear(); holeStates.clear();
    // solve the row as given and under `variants` random chart automorphisms; keep the smallest
    // certificate that replays
    auto solveRow = [&](const vector<pair<int, int>>& rex) -> int {
      for (int i = 0; i < N; i++) delta[i] = 3;
      for (auto [u, dg] : rex) delta[u] = dg;
      State r = S0;
      { auto [a, b] = nonEdge(C, rex); addA(r, a, b); }
      vector<pair<pair<int, int>, vector<int>>> us;
      for (auto& e : unsafe) if (!(r.A[e.first.first] & bit(e.first.second))) us.push_back(e);
      State rx = r; for (auto& e : us) addA(rx, e.first.first, e.first.second);
      openLeaf = false;
      int rt = solve(rx);
      if (openLeaf) { fprintf(stderr, "OPEN leaf: row not refuted\n"); exit(1); }
      for (int k = (int)us.size() - 1; k >= 0; k--) {
        int y = mkl(us[k].second.size() == 4 ? CYC4 : CYC8, 0, us[k].second);
        rt = mk(SPLIT, us[k].first.first, us[k].first.second, y, rt);
      }
      return rt;
    };
    int root = solveRow(ex), total = nodeCount(root);
    mt19937 rng(12345 + (int)totalNodes % 1000);
    for (int t = 0; t < variants && !autGens.empty(); t++) {
      vector<int> pi(N); iota(pi.begin(), pi.end(), 0);
      for (int k = 0; k < 12; k++) { const vector<int>& g = autGens[rng() % autGens.size()]; for (int& x : pi) x = g[x]; }
      vector<int> inv(N); for (int i = 0; i < N; i++) inv[pi[i]] = i;
      vector<pair<int, int>> pex; for (auto [u, dg] : ex) pex.push_back({pi[u], dg});
      int rt = solveRow(pex);
      if (nodeCount(rt) >= total) continue;
      int back = relabel(rt, inv);
      for (int i = 0; i < N; i++) delta[i] = 3;
      for (auto [u, dg] : ex) delta[u] = dg;
      if (!replay(back, s)) { fprintf(stderr, "variant replay failed\n"); return 1; }
      root = back; total = nodeCount(back);
    }
    for (int i = 0; i < N; i++) delta[i] = 3;
    for (auto [u, dg] : ex) delta[u] = dg;
    totalNodes += total;
    if (!replay(root, s)) { fprintf(stderr, "replay failed\n"); return 1; }
    cut(root, s);
    for (auto& p : pieces) holeStates.push_back(p.second);
    // replay every piece and the root against the hole states
    for (size_t k = 0; k < pieces.size(); k++) if (!replay(pieces[k].first, pieces[k].second)) { fprintf(stderr, "piece replay failed\n"); return 1; }
    if (!replay(root, s)) { fprintf(stderr, "root replay failed\n"); return 1; }
    // name and emit
    string rn = rowName(C, ex);
    string exs = "["; for (size_t k = 0; k < ex.size(); k++) { if (k) exs += ", "; exs += "(" + to_string(ex[k].first) + ", " + to_string(ex[k].second) + ")"; } exs += "]";
    auto [na, nb] = nonEdge(C, ex);
    string args = " " + to_string(na) + " " + to_string(nb);
    if (share && C.singleHub) {
      int p = ex[0].first;
      if (!pending.empty() && pending[0].p != p) { emitShared(); pending.clear(); }
      RowOut ro; ro.rn = rn; ro.exs = exs; ro.args = args; ro.p = p; ro.npieces = (int)pieces.size();
      ro.nm = mentionsHub(root, p);
      { string t; emitTerm(t, root); ro.cert = t; }
      for (size_t k = 0; k < pieces.size(); k++) {
        ro.nm = ro.nm || mentionsHub(pieces[k].first, p);
        string t; emitTerm(t, pieces[k].first); ro.pcert.push_back(t); ro.pstate.push_back(stateLit(pieces[k].second));
      }
      pending.push_back(ro);
      rowNames.push_back(rn);
      fprintf(stderr, "row %s: %d nodes, %zu pieces%s\n", rn.c_str(), total, pieces.size(), ro.nm ? "" : ", no mention of the hub");
      continue;
    }
    for (size_t k = 0; k < pieces.size(); k++) {
      string t; emitTerm(t, pieces[k].first);
      file += "/-- Piece " + to_string(k) + " of row `" + rn + "`. -/\nnoncomputable def " + rn + "_c" + to_string(k) + " : Cert :=\n  " + t + "\n\n";
      file += "theorem " + rn + "_p" + to_string(k) + " :\n    Refuted " + to_string(N) + " " + exs + "\n      " + stateLit(pieces[k].second) + " :=\n";
      string rl = "[";
      // holes inside piece k refer to earlier pieces only (pieces are cut bottom-up)
      for (size_t j = 0; j < k; j++) { if (j) rl += ", "; rl += stateLit(pieces[j].second); }
      rl += "]";
      string hr = "refuted_nil";
      for (int j = (int)k - 1; j >= 0; j--) hr = "(refuted_cons " + rn + "_p" + to_string(j) + " " + hr + ")";
      file += "  check_sound (R := " + rl + ") " + hr + " " + rn + "_c" + to_string(k) + " _ _ _ (by decide +kernel)\n\n";
    }
    string t; emitTerm(t, root);
    file += "/-- The certificate of row `" + rn + "`. -/\nnoncomputable def " + rn + "_c : Cert :=\n  " + t + "\n\n";
    string rl = "["; for (size_t j = 0; j < pieces.size(); j++) { if (j) rl += ", "; rl += stateLit(pieces[j].second); } rl += "]";
    string hr = "refuted_nil";
    for (int j = (int)pieces.size() - 1; j >= 0; j--) hr = "(refuted_cons " + rn + "_p" + to_string(j) + " " + hr + ")";
    file += "theorem " + rn + " : Refuted " + to_string(N) + " " + exs + " (init " + to_string(N) + " E cl" + args + ") :=\n";
    file += "  check_sound (R := " + rl + ") " + hr + " " + rn + "_c _ _ _ (by decide +kernel)\n\n";
    rowNames.push_back(rn);
    fprintf(stderr, "row %s: %d nodes, %zu pieces\n", rn.c_str(), total, pieces.size());
    if (++rowsInFile >= rowsPerFile || pieces.size() > 0) flush();
  }
  if (share && C.singleHub && !pending.empty()) { emitShared(); pending.clear(); }
  flush();
  if (!only) {
    // the assembly module: every row of the chart, for p < q in the rim
    char fn[512]; snprintf(fn, sizeof fn, "%s/All.lean", outdir.c_str());
    FILE* f = fopen(fn, "w");
    if (C.hubs.empty()) fprintf(f, "import Mathlib.Tactic.IntervalCases\n");
    for (int k = 0; k < fileNo; k++) fprintf(f, "import %s.Rows%02d\n", C.module.c_str(), k);
    fprintf(f, "\n/-!\n# All rows of `%s`\n\nGenerated by\n`research/eg-diameter-four-hubs/lean-certificate/certgen.cpp`;\ndo not edit by hand. The rows of the chart, one for each %s.\n-/\n\n", C.ns.c_str(),
            C.singleHub ? "placement and degree of the hub" : "placement of the hubs");
    fprintf(f, "namespace %s\n\nopen MathProofs.ErdosGyarfas.DiameterFour.Completion\n\n", C.ns.c_str());
    bool fixedFirst = true;
    for (auto& r : C.rows) if (r[0].first != C.rows[0][0].first) fixedFirst = false;
    if (C.singleHub) {
      // Explicit hub labels accommodate the fold's reused rim slot. The original contiguous
      // suffix form remains unchanged for the order-44 charts.
      vector<int> degs;
      for (auto& r : C.rows) if (find(degs.begin(), degs.end(), r[0].second) == degs.end()) degs.push_back(r[0].second);
      if (C.hubs.empty()) {
        int lo = N;
        for (auto& r : C.rows) lo = min(lo, r[0].first);
        assert(C.rows.size() == (size_t)(N - lo) * degs.size());
        for (size_t k = 0; k < C.rows.size(); k++) assert(C.rows[k][0].first == lo + (int)(k / degs.size()) && C.rows[k][0].second == degs[k % degs.size()]);
        fprintf(f, "/-- Every row of the chart is refuted: the hub at a label `p` from `%d`, with a degree `D` of\n`degrees`. -/\n", lo);
        fprintf(f, "theorem refuted (p D : ℕ) (hp : %d ≤ p) (hp' : p < %d) (hD : D ∈ degrees) :\n"
                   "    Refuted %d [(p, D)] (init %d E cl p p) := by\n", lo, N, N, N);
        fprintf(f, "  simp only [degrees, List.mem_cons, List.mem_nil_iff, or_false] at hD\n  interval_cases p <;> rcases hD with");
        for (size_t k = 0; k < degs.size(); k++) fprintf(f, "%s rfl", k ? " |" : "");
        fprintf(f, "\n  exacts [");
        for (size_t k = 0; k < C.rows.size(); k++)
          fprintf(f, "%s%s", k == 0 ? "" : (k % 6 == 0 ? ",\n    " : ", "), rowName(C, C.rows[k]).c_str());
        fprintf(f, "]\n");
      } else {
        assert(C.rows.size() == C.hubs.size() * degs.size());
        for (size_t k = 0; k < C.rows.size(); k++) assert(C.rows[k][0].first == C.hubs[k / degs.size()] && C.rows[k][0].second == degs[k % degs.size()]);
        fprintf(f, "/-- Every row of the chart is refuted: the hub label belongs to `hubs` and its degree\nto `degrees`. -/\n");
        fprintf(f, "theorem refuted (p D : ℕ) (hp : p ∈ hubs) (hD : D ∈ degrees) :\n"
                   "    Refuted %d [(p, D)] (init %d E cl p p) := by\n", N, N);
        fprintf(f, "  simp only [hubs, degrees, List.mem_cons, List.mem_nil_iff, or_false] at hp hD\n");
        fprintf(f, "  rcases hp with"); for (size_t k = 0; k < C.hubs.size(); k++) fprintf(f, "%s rfl", k ? " |" : "");
        fprintf(f, " <;> rcases hD with"); for (size_t k = 0; k < degs.size(); k++) fprintf(f, "%s rfl", k ? " |" : "");
        fprintf(f, "\n  exacts [");
        for (size_t k = 0; k < C.rows.size(); k++)
          fprintf(f, "%s%s", k == 0 ? "" : (k % 6 == 0 ? ",\n    " : ", "), rowName(C, C.rows[k]).c_str());
        fprintf(f, "]\n");
      }
    } else if (C.rows.size() == 1) {
      auto& r = C.rows[0];
      fprintf(f, "/-- The row of the chart is refuted. -/\ntheorem refuted : Refuted %d [(%d, 4), (%d, 4)] (init %d E cl %d %d) :=\n  r_%d_%d\n",
              N, r[0].first, r[1].first, N, r[0].first, r[1].first, r[0].first, r[1].first);
    } else if (fixedFirst) {
      int p = C.rows[0][0].first, lo = C.rows.front()[1].first, hi = C.rows.back()[1].first + 1;
      fprintf(f, "/-- Every row of the chart is refuted. -/\ntheorem refuted (q : ℕ) (hq : %d ≤ q) (hq' : q < %d) :\n"
                 "    Refuted %d [(%d, 4), (q, 4)] (init %d E cl %d q) := by\n  interval_cases q\n  exacts [", lo, hi, N, p, N, p);
      for (int q = lo; q < hi; q++) fprintf(f, "%sr_%d_%d", q == lo ? "" : (((q - lo) % 6 == 0) ? ",\n    " : ", "), p, q);
      fprintf(f, "]\n");
    } else {
      int lo = C.rows.front()[0].first, hi = N;
      fprintf(f, "/-- Every row of the chart is refuted. -/\ntheorem refuted (p q : ℕ) (hp : %d ≤ p) (hpq : p < q) (hq : q < %d) :\n"
                 "    Refuted %d [(p, 4), (q, 4)] (init %d E cl p q) := by\n  have hp' : p < %d := by omega\n  interval_cases p\n", lo, hi, N, N, hi - 1);
      for (int p = lo; p < hi - 1; p++) {
        fprintf(f, "  · interval_cases q\n    exacts [");
        for (int q = p + 1; q < hi; q++) fprintf(f, "%sr_%d_%d", q == p + 1 ? "" : (((q - p - 1) % 6 == 0) ? ",\n      " : ", "), p, q);
        fprintf(f, "]\n");
      }
    }
    fprintf(f, "\nend %s\n", C.ns.c_str());
    fclose(f);
  }
  fprintf(stderr, "total nodes %lld, files %d\n", totalNodes, fileNo);
  return 0;
}
