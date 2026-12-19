// Generate contact.txt from rows.txt. Only the formula goes into Lean.
// A pair of positive tests at the same leaf certifies Row.Pass.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Positions = array<uint64_t, 4>;
using Features = bitset<386>;
using Indices = vector<size_t>;

struct Entry {
  Positions points{};
  string costs;
  size_t line;
  int size = 0;
};

struct Action {
  array<unsigned, 32> move{};
  array<unsigned, 256> point{};
  explicit Action(array<int, 5> order) {
    for (unsigned m = 0; m < 32; ++m)
      for (int i = 0; i < 5; ++i)
        move[m] |= ((m >> i) & 1) << order[i];
    for (unsigned p = 0; p < 256; ++p) {
      unsigned u = p / 16, v = p % 16;
      u |= (popcount(u) % 2) << 4;
      v |= (1 - popcount(v) % 2) << 4;
      point[p] = 16 * (move[u] % 16) + move[v] % 16;
    }
  }

  Features apply(const Entry &r) const {
    Features f;
    for (int i = 0; i < 256; ++i)
      if ((r.points[i / 64] >> (i % 64)) & 1)
        f.set(point[i]);
    for (int m = 1; m <= 30; ++m)
      for (int k = r.costs[m] - '0'; k < 4; ++k)
        f.set(256 + 4 * (move[m] - 1) + k);
    // The eight witnesses used by the size leaves. Zero-based input lines.
    if (r.line == 1 || r.line == 3 || r.line == 16)
      f.set(384);
    if (r.line == 10238 || r.line == 10406 || r.line == 10657 ||
        r.line == 26597 || r.line == 37572)
      f.set(385);
    return f;
  }
};

int dual(int x) { return x < 256 ? x : x < 384 ? x ^ 3 : x ^ 1; }

struct Side {
  vector<Features> entries;

  array<int, 386> sample(const Indices &rows) const {
    array<int, 386> counts{};
    size_t stride = max<size_t>(1, rows.size() / 1500);
    for (size_t i = 0; i < rows.size(); i += stride) {
      const auto &f = entries[rows[i]];
      for (size_t j = 0; j < counts.size(); ++j)
        counts[j] += f[j];
    }
    return counts;
  }

  array<Indices, 2> partition(const Indices &rows, int feature) const {
    array<Indices, 2> parts;
    for (auto id : rows)
      parts[entries[id][feature]].push_back(id);
    return parts;
  }

  Indices all() const {
    Indices ids(entries.size());
    iota(ids.begin(), ids.end(), 0);
    return ids;
  }
};

struct Search {
  Side left, right;
  vector<int> atoms;
  vector<string> tokens;

  Search() {
    // One position from each pair exchanged by stem symmetry.
    for (int i = 0; i < 256; ++i)
      if (i <= (i ^ (i >> 4)))
        atoms.push_back(i);
    for (int i = 256; i < 376; ++i)
      atoms.push_back(i);
    atoms.push_back(384);
    atoms.push_back(385);
  }

  void read() {
    vector<Entry> rows;
    Entry r;
    while (cin >> r.points[0] >> r.points[1] >> r.points[2] >> r.points[3] >> r.costs) {
      if (r.costs.size() != 32 || r.costs.find_first_not_of("01234") != string::npos)
        throw runtime_error("invalid cut data");
      r.line = rows.size();
      r.size = 0;
      for (auto w : r.points)
        r.size += popcount(w);
      rows.push_back(r);
    }
    if (!cin.eof() || rows.size() != 53305)
      throw runtime_error("incomplete register");
    stable_sort(rows.begin() + 1, rows.end(), [](auto &a, auto &b) { return a.size < b.size; });
    array<int, 5> order{0, 1, 2, 3, 4};
    vector<Action> actions;
    do {
      actions.emplace_back(order);
    } while (next_permutation(order.begin(), order.end()));
    right.entries.reserve(5391396);
    for (size_t i = 1; i < rows.size(); ++i) {
      left.entries.push_back(actions.front().apply(rows[i]));
      unordered_set<Features> seen;
      for (auto &action : actions) {
        auto f = action.apply(rows[i]);
        if (seen.insert(f).second)
          right.entries.push_back(f);
      }
    }
  }

  // Each call builds an expression true on L, with its dual true on R.
  // A sampled score chooses the leaf. Partitions always use all entries.
  void build(const Indices &L, const Indices &R) {
    auto a = left.sample(L), b = right.sample(R);
    int x = -1, score = 0;
    for (int candidate : atoms) {
      int s = a[candidate] * b[dual(candidate)];
      if (s > score) {
        score = s;
        x = candidate;
      }
    }
    if (x < 0)
      throw runtime_error("no separating leaf found");
    auto [l0, l1] = left.partition(L, x);
    auto [r0, r1] = right.partition(R, dual(x));
    tokens.push_back(to_string(x));
    if (l0.empty() && r0.empty())
      return;
    if (l0.size() * R.size() < r0.size() * L.size()) {
      // (x AND F(l1,r0)) OR F(l0,R)
      build(l1, r0);
      tokens.push_back("&");
      if (!l0.empty()) {
        build(l0, R);
        tokens.push_back("|");
      }
    } else {
      // (x OR F(l0,r1)) AND F(L,r0)
      build(l0, r1);
      tokens.push_back("|");
      if (!r0.empty()) {
        build(L, r0);
        tokens.push_back("&");
      }
    }
  }
};

int main() {
  Search s;
  s.read();
  s.build(s.left.all(), s.right.all());
  for (size_t i = 0; i < s.tokens.size(); ++i)
    cout << s.tokens[i] << ((i + 1) % 24 == 0 || i + 1 == s.tokens.size() ? '\n' : ' ');
}
