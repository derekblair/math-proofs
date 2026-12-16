// Standalone external evidence for the finite test in Orbits.lean.
// Reads a finished register on stdin. No discovery order or tree witnesses.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = uint64_t;
using Caps = array<int, 32>;
using Perm = array<int, 5>;
using Count = uint64_t;
void require(bool ok, const string &s) {
  if (!ok)
    throw runtime_error(s);
}
struct Points {
  array<Word, 4> bits{};
  bool operator==(Points const &) const = default;
  bool has(int k) const { return (bits[k / 64] >> (k % 64)) & 1; }
  void set(int k) { bits[k / 64] |= Word{1} << (k % 64); }
  bool meets(const Points &b) const {
    Word w = 0;
    for (int i = 0; i < 4; i++)
      w |= bits[i] & b.bits[i];
    return w != 0;
  }
  bool rich() const {
    for (int i = 0; i < 16; i++) {
      bool h = true, v = true;
      for (int j = 0; j < 16; j++) {
        h &= has(j * 16 + i);
        v &= has(i * 16 + j);
      }
      if (h || v)
        return true;
    }
    return false;
  }
  int mass() const {
    int s = 0;
    for (auto w : bits)
      s += popcount(w);
    return s;
  }
};
struct Hash {
  size_t operator()(const Points &p) const {
    Word s = 0;
    for (auto w : p.bits) {
      w = (w ^ (w >> 30)) * 0xbf58476d1ce4e5b9ULL;
      w = (w ^ (w >> 27)) * 0x94d049bb133111ebULL;
      s = rotl(s, 13) ^ (w ^ (w >> 31));
    }
    return s;
  }
};
struct Record {
  Points points;
  Caps cap;
  bool rich;
};
struct Relabel {
  array<int, 256> point;
  array<int, 32> pull;
  explicit Relabel(Perm e) {
    for (int m = 0; m < 32; m++) {
      int v = 0;
      for (int i = 0; i < 5; i++)
        v |= ((m >> e[i]) & 1) << i;
      pull[m] = v;
    }
    for (int i = 0; i < 256; i++) {
      int total = 1;
      int z = 0;
      for (int j = 0; j < 5; j++) {
        int c = j == 4 ? total : 2 * ((i >> (4 + j)) & 1) + ((i >> j) & 1);
        total ^= c;
        if (e[j] < 4)
          z |= (((c >> 1) * 16) + (c & 1)) << e[j];
      }
      point[i] = z;
    }
  }
  Record operator()(const Record &r) const {
    Record s{};
    for (int i = 0; i < 256; i++)
      if (r.points.has(i))
        s.points.set(point[i]);
    for (int i = 0; i < 32; i++)
      s.cap[i] = r.cap[pull[i]];
    s.rich = s.points.rich();
    return s;
  }
};
struct Product {
  array<Points, 256> table{};
  explicit Product(const Points &a) {
    for (int i = 0; i < 256; i++)
      if (a.has(i))
        for (int j = 0; j < 256; j++) {
          int u = (i % 16) ^ (j / 16) ^ (j % 16), v = (i / 16) ^ (j % 16);
          table[j].set(16 * u + v);
          table[j].set(16 * u + (u ^ v));
        }
  }
  Points operator()(const Points &b) const {
    Points z;
    for (int j = 0; j < 4; j++)
      for (Word w = b.bits[j]; w; w &= w - 1) {
        const auto &add = table[64 * j + countr_zero(w)];
        for (int i = 0; i < 4; i++)
          z.bits[i] |= add.bits[i];
        if ((z.bits[0] & z.bits[1] & z.bits[2] & z.bits[3]) == ~Word{0})
          return z;
      }
    return z;
  }
};
struct Replay {
  vector<Record> representatives, images;
  unordered_map<Points, int, Hash> findImage;
  // Store the point sets in contiguous arrays, with indices into images.
  struct Group {
    vector<Points> sets;
    vector<int> ids;
  };
  Group byMass[257][2];
  void read() {
    Perm e{0, 1, 2, 3, 4};
    vector<Relabel> moves;
    do {
      moves.emplace_back(e);
    } while (next_permutation(e.begin(), e.end()));
    findImage.reserve(6000000);
    images.reserve(6000000);
    string line;
    while (getline(cin, line)) {
      if (representatives.empty())
        require(line == "1 0 0 0 00000000000000001111111111111111", "seed");
      istringstream in(line);
      Record r{};
      for (auto &w : r.points.bits)
        require(bool(in >> w), "word");
      string s;
      require(bool(in >> s) && s.size() == 32, "caps");
      for (int m = 0; m < 32; m++) {
        r.cap[m] = s[m] - '0';
        require(0 <= r.cap[m] && r.cap[m] <= 4, "digit");
      }
      ostringstream canonical;
      for (auto w : r.points.bits)
        canonical << w << ' ';
      canonical << s;
      require(line == canonical.str(), "line encoding");
      require(!findImage.contains(r.points), "repeated orbit");
      r.rich = r.points.rich();
      representatives.push_back(r);
      for (auto const &move : moves) {
        auto q = move(r);
        require(q.rich == r.rich, "richness");
        auto [it, added] = findImage.emplace(q.points, images.size());
        if (!added) {
          require(images[it->second].cap == q.cap, "inconsistent caps");
          continue;
        }
        auto &group = byMass[q.points.mass()][q.rich];
        group.sets.push_back(q.points);
        group.ids.push_back(it->second);
        images.push_back(q);
      }
    }
    require(cin.eof(), "read");
    for (int i = 0; i < 5; i++) {
      Points p;
      p.set(i == 4 ? 0 : 1 << i);
      auto &r = images.at(findImage.at(p));
      for (int s = 0; s < 32; s++)
        require(r.cap[s] >= ((s >> i) & 1), "leaf");
    }
    cerr << "representatives " << representatives.size() << " images "
         << images.size() << " leaves 5\n";
  }
  void verify() {
    Count inspected = 0, disjoint = 0, gaps = 0, steps = 0, covered = 0,
          thin = 0;
    for (auto &a : representatives) {
      int n = a.points.mass();
      thin += !a.rich;
      // If masses sum to >256, intersection and a full product both
      // follow from pigeonhole, since the two summand maps are bijective.
      Product product(a.points);
      for (int m = 0; m <= 256 - n; m++)
        for (int t = 0; t <= 1; t++) {
          auto &b = byMass[m][t];
          inspected += b.sets.size();
          for (size_t j = 0; j < b.sets.size(); j++) {
            auto &p = b.sets[j];
            if (!a.points.meets(p)) {
              disjoint++;
              auto &c = images[b.ids[j]].cap;
              bool robust = true;
              for (int k = 1; k < 31; k++)
                if (a.cap[k] + c[k] < 4) {
                  robust = false;
                  break;
                }
              if (robust) {
                require((!a.rich && t && n <= 8 && m >= 248) ||
                            (a.rich && !t && m <= 8 && n >= 248),
                        "terminal");
                gaps++;
              }
            }
            if (a.rich || t)
              continue;
            steps++;
            Points z = product(p);
            if (z.mass() == 256)
              continue;
            covered++;
            auto &c = images[b.ids[j]].cap;
            auto &d = images.at(findImage.at(z)).cap;
            for (int k = 0; k < 32; k++) {
              int need =
                  min({4, a.cap[k] + c[k], 1 + a.cap[31 - k] + c[31 - k]});
              if (need > d[k])
                throw runtime_error("join cap");
            }
          }
        }
    }
    cout << "thin " << thin << " pairs "
         << Count(images.size()) * representatives.size() << " inspected "
         << inspected << " steps " << steps << " covered " << covered
         << " disjoint " << disjoint << " gaps " << gaps << "\n";
  }
};
int main() {
  Replay r;
  r.read();
  r.verify();
}
