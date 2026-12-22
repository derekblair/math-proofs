// Independent orbit search. A fixed stem is 01. The fifth demand is implicit.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = uint64_t;
struct Profile {
  array<Word, 4> a{};
  bool operator==(Profile const &) const = default;
  void insert(int i) { a[i / 64] |= Word(1) << (i % 64); }
  bool full() const { return (a[0] & a[1] & a[2] & a[3]) == ~Word(0); }
  int mass() const {
    return popcount(a[0]) + popcount(a[1]) + popcount(a[2]) + popcount(a[3]);
  }
  bool disjoint(Profile const &b) const {
    return !((a[0] & b.a[0]) | (a[1] & b.a[1]) | (a[2] & b.a[2]) |
             (a[3] & b.a[3]));
  }
  void add(Profile const &b) {
    for (int i = 0; i < 4; i++)
      a[i] |= b.a[i];
  }
  template <class T> void each(T f) const {
    for (int j = 0; j < 4; j++)
      for (Word v = a[j]; v; v &= v - 1)
        f(j * 64 + countr_zero(v));
  }
  // 1 denotes a full vertical fibre, 2 a horizontal row only.
  int type() const {
    unsigned x = 65535;
    for (int i = 0; i < 16; i++) {
      unsigned term = (a[i / 4] >> (16 * (i % 4))) & 65535;
      if (term == 65535)
        return 1;
      x &= term;
    }
    return x ? 2 : 0;
  }
};
struct Hash {
  size_t operator()(Profile const &f) const {
    Word x = 0;
    for (Word j : f.a)
      x = (x + rotl(j, 23)) * 0x9e3779b97f4a7c15ULL + (j ^ (j >> 25));
    x ^= x >> 29;
    x *= 0xbf58476d1ce4e5b9ULL;
    return x ^ (x >> 31);
  }
};
using Caps = array<unsigned char, 32>;
// Label 4 is reconstructed using total 01 before moving the five bits.
struct Action {
  int ix[256], cut[32];
  Action(array<int, 5> p) {
    for (int mask = 0; mask < 32; mask++) {
      int d = 0;
      for (int i = 0; i < 5; i++)
        if (mask >> i & 1)
          d |= 1 << p[i];
      cut[mask] = d;
    }
    for (int i = 0; i < 256; i++) {
      int v = i % 16, u = i / 16;
      int a = cut[u + 16 * (popcount((unsigned)u) % 2)];
      int b = cut[v + 16 * (1 - popcount((unsigned)v) % 2)];
      ix[i] = ((a & 15) << 4) | (b & 15);
    }
  }
  Profile move(Profile f) const {
    Profile g;
    f.each([&](int i) { g.insert(ix[i]); });
    return g;
  }
  Caps move(Caps c) const {
    Caps d;
    for (int i = 0; i < 32; i++)
      d[cut[i]] = c[i];
    return d;
  }
};
vector<Action> permutations;
using Index = pair<int, int>;
unordered_map<Profile, Index, Hash> labelled;
struct Row {
  Profile f;
  Caps c{};
  int type, mass;
  vector<int> stabilizer;
  vector<pair<int, Profile>> images;
  Row(Profile g) : f(g), type(f.type()), mass(f.mass()) {}
};
deque<Row> rows;
vector<int> groups[257];
long long tested = 0, transitions = 0, thinCount = 0;
int left(int i) { return 16 * (i % 16) + i / 16; }
int right(int i) { return i ^ ((i & 15) * 16); }
int tau(int i) { return i ^ (i >> 4); }
// Precompute both fork orientations for a fixed left operand.
struct Oriented {
  Profile term[256];
  Oriented(Profile a) {
    a.each([&](int i) {
      for (int j = 0; j < 256; j++) {
        int k = left(i) ^ right(j);
        term[j].insert(k);
        term[j].insert(tau(k));
      }
    });
  }
  Profile product(Profile const &b) const {
    Profile s;
    for (int j = 0; j < 4; j++) {
      for (Word v = b.a[j]; v; v &= v - 1) {
        s.add(term[j * 64 + countr_zero(v)]);
        if (s.full())
          return s;
      }
    }
    return s;
  }
};
Index intern(Profile const &f) {
  auto k = labelled.find(f);
  if (k != labelled.end())
    return k->second;
  int n = rows.size();
  rows.emplace_back(f);
  auto &r = rows[n];
  for (int i = 0; i < 120; i++) {
    Profile g = permutations[i].move(f);
    if (g == f)
      r.stabilizer.push_back(i);
    if (labelled.emplace(g, Index{n, i}).second)
      r.images.emplace_back(i, g);
  }
  assert(r.images.size() * r.stabilizer.size() == 120);
  if (!r.type) {
    groups[r.mass].push_back(n);
    thinCount++;
  }
  return {n, 0};
}
// Pull the ordered cut bounds back to the stored representative and
// close under its stabilizer. Several different joins can contribute.
bool update(int x, int y, int orient, int z, int out) {
  auto &a = rows[x].c;
  Caps b = permutations[orient].move(rows[y].c);
  Caps d;
  for (int j = 0; j < 32; j++) {
    int i = permutations[out].cut[j], k = 31 - i;
    d[j] = min({4, a[i] + b[i], 1 + a[k] + b[k]});
  }
  bool grew = false;
  auto &r = rows[z];
  auto &cur = r.c;
  for (int j = 0; j < 32; j++)
    if (cur[j] < d[j]) {
      grew = true;
      for (int h : r.stabilizer) {
        int k = permutations[h].cut[j];
        cur[k] = max(d[j], cur[k]);
      }
    }
  return grew;
}
struct Transition {
  int x, y, orient, z, out;
};
// A non-full product has mass at least that of either factor.
// Resolve same-mass dependencies to a fixed point before continuing.
// The separate verifier does not rely on this traversal or symmetry.
void closure() {
  array<int, 5> id{0, 1, 2, 3, 4};
  do {
    permutations.emplace_back(id);
  } while (next_permutation(id.begin(), id.end()));
  labelled.reserve(7500000);
  Profile a;
  a.insert(0);
  intern(a);
  for (int i = 0; i < 32; i++)
    rows[0].c[i] = i >> 4;
  for (int n = 1; n < 256; n++) {
    if (groups[n].empty())
      continue;
    vector<Transition> again;
    for (int i = 0; i < (int)groups[n].size(); i++) {
      int x = groups[n][i];
      Oriented X(rows[x].f);
      for (int m = 1; m <= min(n, 256 - n); m++) {
        int end = m == n ? i + 1 : (int)groups[m].size();
        for (int k = 0; k < end; k++) {
          int y = groups[m][k];
          for (auto const &[p, g] : rows[y].images) {
            tested++;
            Profile f = X.product(g);
            if (f.full())
              continue;
            transitions++;
            auto [z, q] = intern(f);
            assert(rows[z].mass >= n);
            update(x, y, p, z, q);
            if (!rows[z].type && rows[z].mass == n)
              again.push_back(Transition{x, y, p, z, q});
          }
        }
      }
    }
    bool repeat = true;
    int passes = 0;
    while (repeat) {
      repeat = false;
      passes++;
      for (auto [x, y, p, z, q] : again)
        repeat |= update(x, y, p, z, q);
    }
    // All same-mass operands are now final, so update larger targets
    // and rich births once more even if the last pass was the first.
    if (!again.empty()) {
      for (int x : groups[n]) {
        Oriented X(rows[x].f);
        for (int m = 1; m <= min(n, 256 - n); m++)
          for (int y : groups[m]) {
            if (m == n && y > x)
              continue;
            for (auto const &[p, g] : rows[y].images) {
              Profile f = X.product(g);
              if (f.full())
                continue;
              auto [z, q] = labelled.at(f);
              bool diff = update(x, y, p, z, q);
              assert(!diff || rows[z].type || rows[z].mass > n);
            }
          }
      }
    }
    cerr << "mass " << n << " (+ " << groups[n].size() << ") thin " << thinCount
         << " rows " << rows.size() << " labels " << labelled.size()
         << " forks " << tested << " nonfull " << transitions << " rounds "
         << passes << endl;
  }
}
int main() {
  closure();
  for (const auto &r : rows) {
    for (auto w : r.f.a)
      cout << w << ' ';
    for (auto term : r.c)
      cout << int(term);
    cout << '\n';
  }
  cout.flush();
  return !cout;
}
