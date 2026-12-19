// Certificate generator for the thin-join tail (Register.tailClosed).
// Reads the register and writes the hints that the Lean kernel checks in
// lean/MathProofs/PrescribedCDC/Tail*.lean. Nothing here is trusted: the
// kernel recomputes every product, and a hint can only make a check fail.
//
//   tailcert rows.txt [threads] > tail.txt 2> tail.log
//
// Conventions follow the Lean definitions:
//   index p = 16*nibble(pvec p) + nibble(vvec p)
//   forkOne index = K(i) ^ R(j), K(16a+b) = 16b+a, R(16a+b) = 16(a^b)+b
//   forkTwo index = mate(forkOne index), mate(x) = x ^ (x >> 4)
//   (b.act f): x in points <-> rho_f(x) in b, rho_f(16u+v) = 16 c0(u) + c1(v)
//   with c_t(u) = sum_i ext_t(u)[f(i)] 2^i, ext_t(u)[4] = t ^ parity(u)
//   (b.act f).cap at mask m = b.cap at mu_f(m) = sum_i bit(m, f(i)) 2^i
//
// Output. One line `thin q_0 ... q_{N-1}` lists the register positions of
// the thin rows of `rest`, sorted by size and then position. Then, for each
// left operand t = 0..N-1 in order, a line `left hi` gives the end of its
// window of right operands, followed by its chunks.
//   chunk b0 nb lo hi exact pm
// A chunk tests right operands lo <= u < hi in all 120 relative orders,
// inside the window of 64-row blocks b0 <= B < b0+nb. `pm` (hex) selects the
// translations used: all 256 bits for an exact chunk. An exact chunk is
// followed by its runs, one per relabelling f that some witness needs:
//   run f w_1 ... w_n
// with the register positions w_i of the witnesses moved by f.
//
// The chunks are sized by a model of the memory that the kernel keeps while
// checking one chunk (see chunkMb), so that each fits in one declaration.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = uint64_t;

static void require(bool ok, const char *what) {
  if (!ok) throw runtime_error(what);
}

struct Pts {
  array<Word, 4> w{};
  bool operator==(const Pts &) const = default;
  bool operator<(const Pts &o) const { return w < o.w; }
  bool has(int k) const { return (w[k >> 6] >> (k & 63)) & 1; }
  void set(int k) { w[k >> 6] |= Word{1} << (k & 63); }
  int mass() const {
    int s = 0;
    for (auto x : w) s += popcount(x);
    return s;
  }
  bool full() const { return (w[0] & w[1] & w[2] & w[3]) == ~Word{0}; }
  bool rich() const {
    for (int i = 0; i < 16; i++) {
      bool row = true, col = true;
      for (int j = 0; j < 16; j++) {
        row &= has(16 * i + j);
        col &= has(16 * j + i);
      }
      if (row || col) return true;
    }
    return false;
  }
};
struct PtsHash {
  size_t operator()(const Pts &p) const {
    Word s = 0;
    for (auto w : p.w) {
      w = (w ^ (w >> 30)) * 0xbf58476d1ce4e5b9ULL;
      w = (w ^ (w >> 27)) * 0x94d049bb133111ebULL;
      s = rotl(s, 13) ^ (w ^ (w >> 31));
    }
    return s;
  }
};
using Caps = array<uint8_t, 32>;
struct Entry {
  Pts p;
  Caps c;
  bool rich;
  int q;  // register position, -1 for the seed
};

static int K(int i) { return 16 * (i % 16) + i / 16; }
static int R(int j) { return 16 * ((j / 16) ^ (j % 16)) + j % 16; }
static int mate(int x) { return x ^ (x >> 4); }

// Lane e = 60(m3-3) + 20(m2-2) + 5(m1-1) + m0 has the Group.e code
// 125 m3 + 25 m2 + 5 m1 + m0, f(i) = swap(0,m0)(swap(1,m1)(swap(2,m2)(swap(3,m3)(i)))).
struct Lane {
  array<int, 5> f;
  array<uint8_t, 256> rho;
  array<uint8_t, 32> mu;
};
static int swp(int a, int b, int x) { return x == a ? b : (x == b ? a : x); }
static vector<Lane> lanes() {
  vector<Lane> out;
  set<array<int, 5>> seen;
  for (int m3 = 3; m3 < 5; m3++)
    for (int m2 = 2; m2 < 5; m2++)
      for (int m1 = 1; m1 < 5; m1++)
        for (int m0 = 0; m0 < 5; m0++) {
          Lane L{};
          for (int i = 0; i < 5; i++)
            L.f[i] = swp(0, m0, swp(1, m1, swp(2, m2, swp(3, m3, i))));
          require(seen.insert(L.f).second, "lane codes not distinct");
          auto comp = [&](int t, int u) {
            int ext[5];
            for (int j = 0; j < 4; j++) ext[j] = (u >> j) & 1;
            ext[4] = t ^ (popcount(unsigned(u)) & 1);
            int c = 0;
            for (int i = 0; i < 4; i++) c |= ext[L.f[i]] << i;
            return c;
          };
          for (int x = 0; x < 256; x++) L.rho[x] = 16 * comp(0, x / 16) + comp(1, x % 16);
          for (int m = 0; m < 32; m++) {
            int v = 0;
            for (int i = 0; i < 5; i++) v |= ((m >> L.f[i]) & 1) << i;
            L.mu[m] = v;
          }
          out.push_back(L);
        }
  require(out.size() == 120, "lane count");
  return out;
}
static Pts actPts(const Lane &L, const Pts &b) {
  Pts s;
  for (int x = 0; x < 256; x++)
    if (b.has(L.rho[x])) s.set(x);
  return s;
}
static Caps actCaps(const Lane &L, const Caps &c) {
  Caps d;
  for (int m = 0; m < 32; m++) d[m] = c[L.mu[m]];
  return d;
}
static Caps joinCaps(const Caps &a, const Caps &b) {
  Caps d;
  for (int m = 0; m < 32; m++) d[m] = min({4, a[m] + b[m], 1 + a[31 - m] + b[31 - m]});
  return d;
}

struct Product {
  array<Pts, 256> table{};
  explicit Product(const Pts &a) {
    for (int i = 0; i < 256; i++)
      if (a.has(i))
        for (int j = 0; j < 256; j++) {
          int z = K(i) ^ R(j);
          table[j].set(z);
          table[j].set(mate(z));
        }
  }
  Pts operator()(const Pts &b) const {
    Pts z;
    for (int k = 0; k < 4; k++)
      for (Word x = b.w[k]; x; x &= x - 1) {
        const auto &add = table[64 * k + countr_zero(x)];
        for (int i = 0; i < 4; i++) z.w[i] |= add.w[i];
      }
    return z;
  }
};

static vector<Entry> readRegister(const char *path) {
  ifstream in(path);
  require(bool(in), "cannot open register");
  string line;
  vector<Entry> rows;
  int L = -1;
  while (getline(in, line)) {
    if (line.empty()) continue;
    istringstream s(line);
    Entry r{};
    for (auto &w : r.p.w) require(bool(s >> w), "word");
    string c;
    require(bool(s >> c) && c.size() == 32, "caps");
    for (int m = 0; m < 32; m++) r.c[m] = c[m] - '0';
    r.rich = r.p.rich();
    r.q = L < 0 ? -1 : (L < 56 ? L : 256 * ((L - 56) / 256 + 1) + (L - 56) % 256);
    rows.push_back(r);
    L++;
  }
  return rows;
}

// Kernel memory model in megabytes, fitted to benchmarks of single chunks:
// every product, window, pairing and conjunction keeps 256 entries of nb
// blocks of 960 bytes, an exact chunk adds its comparison tables, and each
// witness keeps its own comparisons. The cap leaves room in one declaration.
static double chunkMb(int keys, int nb, bool exact, size_t groups) {
  double mb = 0.25 * (keys + 4) * nb;
  if (exact) mb += 0.4 * nb + groups * (0.33 + 0.062 * nb);
  return mb;
}
static const double maxChunkMb = 850;

struct Chunk {
  int b0, nb, lo, hi;
  bool exact;
  Pts pm;
  vector<uint32_t> groups;  // witness position w | lane f << 16
  double mb;
};
struct Left {
  int hi = 0;
  vector<Chunk> chunks;
  long nf = 0;
};

static string hexOf(const Pts &p) {
  string s;
  bool lead = true;
  static const char *d = "0123456789abcdef";
  for (int k = 3; k >= 0; k--)
    for (int b = 60; b >= 0; b -= 4) {
      int x = (p.w[k] >> b) & 15;
      if (lead && x == 0) continue;
      lead = false;
      s += d[x];
    }
  return lead ? "0" : s;
}

int main(int argc, char **argv) {
  require(argc >= 2, "usage: tailcert rows.txt [threads]");
  int threads = argc > 2 ? atoi(argv[2]) : 8;
  auto reg = readRegister(argv[1]);
  auto lane = lanes();
  // Thin rows of rest, sorted by (mass, position).
  vector<int> thin;
  for (int r = 1; r < (int)reg.size(); r++)
    if (!reg[r].rich) thin.push_back(r);
  sort(thin.begin(), thin.end(), [&](int x, int y) {
    int mx = reg[x].p.mass(), my = reg[y].p.mass();
    return mx != my ? mx < my : reg[x].q < reg[y].q;
  });
  int N = thin.size();
  vector<int> mass(N);
  for (int t = 0; t < N; t++) mass[t] = reg[thin[t]].p.mass();
  // Witness images over the rows of rest and all lanes; the first found wins.
  unordered_map<Pts, pair<int, int>, PtsHash> image;  // points -> (row, lane)
  image.reserve(6600000);
  for (int r = 1; r < (int)reg.size(); r++)
    for (int e = 0; e < 120; e++) image.emplace(actPts(lane[e], reg[r].p), make_pair(r, e));
  cerr << "register " << reg.size() << " thin " << N << " images " << image.size() << "\n";
  vector<Pts> acted(size_t(N) * 120);
  vector<Caps> actedCaps(size_t(N) * 120);
  for (int t = 0; t < N; t++)
    for (int e = 0; e < 120; e++) {
      acted[size_t(t) * 120 + e] = actPts(lane[e], reg[thin[t]].p);
      actedCaps[size_t(t) * 120 + e] = actCaps(lane[e], reg[thin[t]].c);
    }
  vector<Left> res(N);
  atomic<int> next{0};
  mutex mu;
  long missing = 0, capfail = 0;

  // H over rows [r0,r1): bit (u-r0)*120+e of H[y] says R(y) is a point of B'(u,e).
  auto buildH = [&](int r0, int r1, int &nw) {
    int S = (r1 - r0) * 120;
    nw = (S + 63) / 64;
    vector<Word> H(size_t(256) * nw, 0);
    for (int u = r0; u < r1; u++)
      for (int e = 0; e < 120; e++) {
        const Pts &b = acted[size_t(u) * 120 + e];
        int s = (u - r0) * 120 + e;
        for (int y = 0; y < 256; y++)
          if (b.has(R(y))) H[size_t(y) * nw + (s >> 6)] |= Word{1} << (s & 63);
      }
    return H;
  };
  // Greedy cover of all slots of rows [r0,r1) by T_k[z] = H[z^k] | H[mate(z)^k].
  auto cover = [&](int r0, int r1, const vector<int> &cand) {
    int nw;
    auto H = buildH(r0, r1, nw);
    int S = (r1 - r0) * 120;
    vector<Word> unc(size_t(256) * nw);
    for (int z = 0; z < 256; z++)
      for (int i = 0; i < nw; i++)
        unc[size_t(z) * nw + i] = (i == nw - 1 && S % 64) ? (Word{1} << (S % 64)) - 1 : ~Word{0};
    auto h = [&](int y) { return &H[size_t(y) * nw]; };
    auto gain = [&](int k) {
      long g = 0;
      for (int z = 0; z < 256; z++) {
        const Word *a = h(z ^ k), *b = h(mate(z) ^ k), *u = &unc[size_t(z) * nw];
        for (int i = 0; i < nw; i++) g += popcount((a[i] | b[i]) & u[i]);
      }
      return g;
    };
    priority_queue<pair<long, int>> pq;
    for (int k : cand) pq.push({gain(k), k});
    vector<int> chosen;
    long left = 0;
    for (auto w : unc) left += popcount(w);
    while (left > 0) {
      require(!pq.empty(), "cover impossible");
      auto [g0, k] = pq.top();
      pq.pop();
      long g = gain(k);
      if (!pq.empty() && g < pq.top().first) {
        pq.push({g, k});
        continue;
      }
      require(g > 0, "cover stalled");
      chosen.push_back(k);
      for (int z = 0; z < 256; z++) {
        const Word *a = h(z ^ k), *b = h(mate(z) ^ k);
        Word *u = &unc[size_t(z) * nw];
        for (int i = 0; i < nw; i++) u[i] &= ~(a[i] | b[i]);
      }
      left -= g;
    }
    return chosen;
  };

  auto work = [&]() {
    while (true) {
      int t = next++;
      if (t >= N) break;
      Left L;
      const Entry &a = reg[thin[t]];
      int hi = t;
      while (hi < N && mass[t] + mass[hi] <= 256) hi++;
      L.hi = hi;
      if (hi > t) {
        Product prod(a.p);
        int na = a.p.mass();
        vector<int> cand;
        for (int i = 0; i < 256; i++)
          if (a.p.has(i)) cand.push_back(K(i));
        // Per row: the distinct non-full products and their witnesses.
        vector<map<Pts, uint32_t>> rowGroups(hi - t);
        int m = t;
        for (int u = t; u < hi; u++) {
          auto &G = rowGroups[u - t];
          for (int e = 0; e < 120; e++) {
            Pts z = prod(acted[size_t(u) * 120 + e]);
            if (z.full()) continue;
            L.nf++;
            m = u + 1;
            auto it = image.find(z);
            if (it == image.end()) {
              lock_guard<mutex> g(mu);
              missing++;
              continue;
            }
            auto [r, f] = it->second;
            Caps need = joinCaps(a.c, actedCaps[size_t(u) * 120 + e]);
            Caps have = actCaps(lane[f], reg[r].c);
            for (int k = 0; k < 32; k++)
              if (need[k] > have[k]) {
                lock_guard<mutex> g(mu);
                capfail++;
                break;
              }
            G.emplace(z, uint32_t(reg[r].q) | uint32_t(f) << 16);
          }
        }
        Pts all;
        all.w.fill(~Word{0});
        // Exact chunks over [t,m): merge 64-row pieces while the cost allows,
        // and split a piece by rows when its groups alone are too many.
        auto flush = [&](int b0, int nb, int lo, int hi2, map<Pts, uint32_t> &gs) {
          Chunk c{b0, nb, lo, hi2, true, all, {}, 0};
          for (auto &[z, g] : gs) c.groups.push_back(g);
          c.mb = chunkMb(na, nb, true, c.groups.size());
          L.chunks.push_back(move(c));
        };
        int u = t;
        while (u < m) {
          int b0 = u / 64, lo = u;
          map<Pts, uint32_t> gs;
          int nb = 1, end = u;
          while (end < m) {
            int B = end / 64;
            int pieceEnd = min(m, 64 * B + 64);
            // try adding rows [end, pieceEnd) one row at a time when needed
            map<Pts, uint32_t> trial = gs;
            for (int v = end; v < pieceEnd; v++)
              for (auto &kv : rowGroups[v - t]) trial.insert(kv);
            int nbT = B - b0 + 1;
            if (chunkMb(na, nbT, true, trial.size()) <= maxChunkMb) {
              gs = move(trial);
              end = pieceEnd;
              nb = nbT;
              continue;
            }
            if (end > lo) break;  // close the chunk before this piece
            // a single piece is too heavy: take as many rows as fit
            int v = end;
            while (v < pieceEnd) {
              map<Pts, uint32_t> t2 = gs;
              for (auto &kv : rowGroups[v - t]) t2.insert(kv);
              if (v > end && chunkMb(na, 1, true, t2.size()) > maxChunkMb) break;
              gs = move(t2);
              v++;
            }
            end = v;
            nb = 1;
            break;
          }
          flush(b0, nb, lo, end, gs);
          u = end;
        }
        // Cheap chunks over [m,hi): one greedy cover per chunk, halving when heavy.
        vector<pair<int, int>> todo;
        if (hi > m) todo.push_back({m, hi});
        while (!todo.empty()) {
          auto [lo, h2] = todo.back();
          todo.pop_back();
          auto P = cover(lo, h2, cand);
          int b0 = lo / 64, nb = (h2 - 1) / 64 - b0 + 1;
          double mb = chunkMb(P.size(), nb, false, 0);
          if (mb > maxChunkMb && nb > 1) {
            int mid = 64 * (b0 + nb / 2);
            todo.push_back({mid, h2});
            todo.push_back({lo, mid});
            continue;
          }
          Pts pm;
          for (int i = 0; i < 256; i++)
            if (a.p.has(i) && find(P.begin(), P.end(), K(i)) != P.end()) pm.set(i);
          L.chunks.push_back(Chunk{b0, nb, lo, h2, false, pm, {}, mb});
        }
        sort(L.chunks.begin(), L.chunks.end(),
             [](const Chunk &x, const Chunk &y) { return x.lo < y.lo; });
      }
      lock_guard<mutex> g(mu);
      res[t] = move(L);
      if (t % 200 == 0) cerr << "left " << t << "\n";
    }
  };
  vector<thread> ts;
  for (int i = 0; i < threads; i++) ts.emplace_back(work);
  for (auto &x : ts) x.join();
  cerr << "missing " << missing << " capfail " << capfail << "\n";
  require(missing == 0 && capfail == 0, "register is not closed");

  printf("thin");
  for (int t = 0; t < N; t++) printf(" %d", reg[thin[t]].q);
  printf("\n");
  long chunks = 0, exact = 0, groups = 0, runs = 0, nf = 0;
  double mb = 0, total = 0;
  for (int t = 0; t < N; t++) {
    printf("left %d\n", res[t].hi);
    nf += res[t].nf;
    for (auto &c : res[t].chunks) {
      printf("chunk %d %d %d %d %d %s\n", c.b0, c.nb, c.lo, c.hi, c.exact ? 1 : 0,
             hexOf(c.pm).c_str());
      // runs by lane, witnesses in the order of their products
      map<int, vector<int>> byLane;
      for (auto g : c.groups) byLane[int(g >> 16)].push_back(int(g & 0xFFFF));
      for (auto &[f, ws] : byLane) {
        printf("run %d", f);
        for (int w : ws) printf(" %d", w);
        printf("\n");
      }
      chunks++;
      exact += c.exact;
      groups += c.groups.size();
      runs += byLane.size();
      mb = max(mb, c.mb);
      total += c.mb;
    }
  }
  cerr << "chunks " << chunks << " exact " << exact << " groups " << groups << " runs " << runs
       << " nf " << nf << " model total " << total / 1024 << " GB, max " << mb << " MB\n";
  return 0;
}
