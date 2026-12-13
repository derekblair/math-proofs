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
enum Ty { SPLIT, SAT, CYC4, CYC8, DEG, FAR, HOLE };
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

static int solveFastU(State s, U ignoreMask) {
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

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: certgen CHART OUTDIR [ROWS_PER_FILE] [PIECE_LIMIT] [VARIANTS]\n"); return 2; }
  string chartName = argv[1], outdir = argv[2];
  if (chartName == "U-S41Hex") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUS41Hex(outdir); return 0; }
  if (chartName == "U-S41H") { limit = argc > 3 ? atoi(argv[3]) : 4000; runUS41H(outdir); return 0; }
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
