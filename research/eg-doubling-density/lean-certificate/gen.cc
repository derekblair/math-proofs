// gen.cc -- certificate generator for the Lean proof of Claim cl:excl.
//
// For a pair (K, D) this program closes, level by level, the class of
// ordered graphs on j = 0, 1, ..., K vertices in which every vertex has at
// most two earlier neighbours, with no 4- or 8-cycle and deficit at most D
// (deficit = sum over vertices of 2 - #earlier neighbours).  Graphs are
// stored up to relabelling: each level keeps one canonical representative
// per isomorphism class.  For every representative and every way of
// attaching the next vertex (a "key": two, one or no earlier neighbours,
// costing 0, 1 or 2 deficit) it records either
//   * nothing, when the key costs too much or the two chosen neighbours
//     have a common neighbour (a 4-cycle through the new vertex);
//   * a path a-p1-...-p5-b between the two chosen neighbours (an 8-cycle
//     through the new vertex); or
//   * the representative t of the extension and a relabelling tau with
//     rep_t(x, y) => extension(tau x, tau y).
// The Lean kernel replays these records with EGDoubling.Cert.groupOK
// (lean/MathProofs/ErdosGyarfas/Doubling/Kernel.lean); soundness of the
// replay is EGDoubling.covered_step (Doubling/Sound.lean).  Nothing here is
// trusted: a wrong record makes the kernel check fail.
//
// Encodings (all little-endian bit strings, packed into natural numbers):
//   representative slot at level j, width 10 + 16 j bits:
//     deficit (4 bits) | edge count m (6 bits) | 2j edges x<y as nibbles
//     (x in the low nibble), unused edges zero;
//   R blocks: 64 slots per block;
//   C blocks: the records of 8 consecutive representatives, in the order
//     pairs a<b (a outer, b inner; 4-cycle pairs skipped),
//       bit 1 + five path nibbles, or bit 0 + accept record;
//     then singles a (if d+1 <= D): accept record;
//     then the isolated key (if d+2 <= D): accept record;
//   accept record at level j: target index (12 bits) + j+1 nibbles tau.
//
// Usage: gen K D out.txt      (K <= 16, D <= 15)
// Output: plain text read by emit.py.
#include <bits/stdc++.h>
using namespace std;
using Mask = uint32_t;

static int K, D;

// Simple path of `len` edges from u to v avoiding `used`; the inner
// vertices are appended to `out`.
static bool find_path(const vector<Mask>& nb, int u, int v, int len, Mask used,
                      vector<int>& out) {
  if (len == 1) return (nb[u] >> v) & 1u;
  Mask c = nb[u] & ~(used | (1u << v));
  while (c) {
    int w = __builtin_ctz(c);
    c &= c - 1;
    out.push_back(w);
    if (find_path(nb, w, v, len - 1, used | (1u << w), out)) return true;
    out.pop_back();
  }
  return false;
}

// Colour refinement (1-dimensional Weisfeiler-Leman) of a colouring.
static vector<int> refine(const vector<Mask>& r, int n, vector<int> col) {
  while (true) {
    vector<vector<int>> keys(n);
    for (int i = 0; i < n; i++) {
      vector<int> s{col[i]}, nc;
      Mask m = r[i];
      while (m) {
        int w = __builtin_ctz(m);
        m &= m - 1;
        nc.push_back(col[w]);
      }
      sort(nc.begin(), nc.end());
      s.insert(s.end(), nc.begin(), nc.end());
      keys[i] = s;
    }
    vector<vector<int>> uk = keys;
    sort(uk.begin(), uk.end());
    uk.erase(unique(uk.begin(), uk.end()), uk.end());
    vector<int> nc(n);
    for (int i = 0; i < n; i++) nc[i] = lower_bound(uk.begin(), uk.end(), keys[i]) - uk.begin();
    if (n == 0) return col;
    int a = *max_element(col.begin(), col.end()) + 1;
    int b = *max_element(nc.begin(), nc.end()) + 1;
    if (b == a) return nc;
    col = nc;
  }
}

// Canonical form by individualization-refinement: the lexicographically
// least relabelled adjacency list over all leaves of the search tree.
static vector<Mask> best;
static bool have;
static vector<int> bestperm;

static void canon_rec(const vector<Mask>& r, int n, vector<int> col) {
  col = refine(r, n, col);
  int nc = n ? *max_element(col.begin(), col.end()) + 1 : 0;
  vector<int> cnt(nc, 0);
  for (int c : col) cnt[c]++;
  int target = -1;
  for (int c = 0; c < nc; c++)
    if (cnt[c] > 1) {
      target = c;
      break;
    }
  if (target < 0) {
    vector<Mask> enc(n, 0);
    for (int i = 0; i < n; i++) {
      Mask m = r[i], o = 0;
      while (m) {
        int w = __builtin_ctz(m);
        m &= m - 1;
        o |= 1u << col[w];
      }
      enc[col[i]] = o;
    }
    if (!have || enc < best) {
      best = enc;
      have = true;
      bestperm = col;
    }
    return;
  }
  for (int v = 0; v < n; v++)
    if (col[v] == target) {
      vector<int> c2(n);
      for (int i = 0; i < n; i++)
        c2[i] = (col[i] < target) ? col[i]
                : (col[i] == target ? (i == v ? target : target + 1) : col[i] + 1);
      canon_rec(r, n, c2);
    }
}

static vector<Mask> canon(const vector<Mask>& r, int n, vector<int>& perm) {
  have = false;
  canon_rec(r, n, vector<int>(n, 0));
  perm = bestperm;
  return best;
}

struct Bits {
  vector<uint8_t> b;
  void put(unsigned long long v, int w) {
    for (int i = 0; i < w; i++) b.push_back((v >> i) & 1ull);
  }
  string hex() const {
    if (b.empty()) return "0";
    string s;
    int n = b.size(), nd = (n + 3) / 4;
    for (int d = nd - 1; d >= 0; d--) {
      int v = 0;
      for (int k = 3; k >= 0; k--) {
        int i = 4 * d + k;
        v = v * 2 + (i < n ? b[i] : 0);
      }
      s.push_back("0123456789abcdef"[v]);
    }
    size_t p = s.find_first_not_of('0');
    return p == string::npos ? "0" : s.substr(p);
  }
};

int main(int argc, char** argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: gen K D out.txt\n");
    return 1;
  }
  K = atoi(argv[1]);
  D = atoi(argv[2]);
  if (K < 1 || K > 16 || D < 0 || D > 15) {
    fprintf(stderr, "need 1 <= K <= 16 and 0 <= D <= 15\n");
    return 1;
  }
  const int RB = 64, CB = 8;
  vector<vector<vector<Mask>>> reps(K + 1);
  vector<vector<int>> defs(K + 1);
  vector<map<vector<Mask>, int>> idx(K + 1);
  reps[0].push_back({});
  defs[0].push_back(0);
  idx[0][{}] = 0;
  vector<vector<Bits>> cblocks(K + 1);
  long long nW = 0, nA = 0, nC4 = 0;
  for (int j = 0; j < K; j++) {
    int n = j;
    for (size_t ri = 0; ri < reps[j].size(); ri++) {
      if (ri % CB == 0) cblocks[j].push_back(Bits());
      Bits& cb = cblocks[j].back();
      const vector<Mask> rep = reps[j][ri];
      int d = defs[j][ri];
      auto accept = [&](Mask key, int cost) {
        vector<Mask> r2 = rep;
        r2.push_back(key);
        for (int u = 0; u < n; u++)
          if ((key >> u) & 1) r2[u] |= 1u << n;
        vector<int> perm;
        auto c = canon(r2, n + 1, perm);
        int t;
        auto it = idx[j + 1].find(c);
        if (it == idx[j + 1].end()) {
          t = reps[j + 1].size();
          idx[j + 1][c] = t;
          reps[j + 1].push_back(c);
          defs[j + 1].push_back(d + cost);
        } else {
          t = it->second;
          if (defs[j + 1][t] != d + cost) {
            fprintf(stderr, "deficit mismatch\n");
            exit(3);
          }
        }
        if (t >= (1 << 12)) {
          fprintf(stderr, "too many representatives\n");
          exit(4);
        }
        vector<int> inv(n + 1);
        for (int u = 0; u <= n; u++) inv[perm[u]] = u;
        cb.put(t, 12);
        for (int x = 0; x <= n; x++) cb.put(inv[x], 4);
        nA++;
      };
      for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) {
          if (rep[a] & rep[b]) {
            nC4++;
            continue;
          }
          vector<int> path;
          if (find_path(rep, a, b, 6, (1u << a) | (1u << b), path)) {
            if (path.size() != 5) {
              fprintf(stderr, "bad path\n");
              exit(5);
            }
            cb.put(1, 1);
            for (int p : path) cb.put(p, 4);
            nW++;
          } else {
            cb.put(0, 1);
            accept((1u << a) | (1u << b), 0);
          }
        }
      if (d + 1 <= D)
        for (int a = 0; a < n; a++) accept(1u << a, 1);
      if (d + 2 <= D) accept(0, 2);
    }
  }
  FILE* f = fopen(argv[3], "w");
  if (!f) {
    perror("fopen");
    return 1;
  }
  fprintf(f, "eg-doubling-lean-cert v1\nK %d\nD %d\n", K, D);
  for (int j = 0; j <= K; j++) fprintf(f, "N %d %zu\n", j, reps[j].size());
  for (int j = 0; j <= K; j++) {
    fprintf(f, "R %d", j);
    size_t nb = (reps[j].size() + RB - 1) / RB;
    for (size_t b = 0; b < nb; b++) {
      Bits B;
      for (size_t i = b * RB; i < min(reps[j].size(), (b + 1) * RB); i++) {
        vector<pair<int, int>> es;
        for (int u = 0; u < j; u++)
          for (int v = u + 1; v < j; v++)
            if ((reps[j][i][u] >> v) & 1u) es.push_back({u, v});
        if ((int)es.size() > 2 * j) {
          fprintf(stderr, "too many edges\n");
          exit(6);
        }
        B.put(defs[j][i], 4);
        B.put(es.size(), 6);
        for (int e = 0; e < 2 * j; e++) {
          if (e < (int)es.size()) {
            B.put(es[e].first, 4);
            B.put(es[e].second, 4);
          } else
            B.put(0, 8);
        }
      }
      fprintf(f, " %s", B.hex().c_str());
    }
    fprintf(f, "\n");
  }
  for (int j = 0; j < K; j++) {
    fprintf(f, "C %d", j);
    for (size_t b = 0; b < cblocks[j].size(); b++) fprintf(f, " %s", cblocks[j][b].hex().c_str());
    fprintf(f, "\n");
  }
  fclose(f);
  fprintf(stderr, "K=%d D=%d witnesses=%lld accepts=%lld c4skips=%lld reps:", K, D, nW, nA, nC4);
  for (int j = 0; j <= K; j++) fprintf(stderr, " %zu", reps[j].size());
  fprintf(stderr, "\n");
  return 0;
}
