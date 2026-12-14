// Independent witness producer for single-byte-order graph6, 4 <= n <= 20.
// Standard output contains one mixed-radix code for each input graph.
// The separate census verifier takes only these codes, never the input graphs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = unsigned;
using Wide = unsigned __int128;
constexpr Word bit(int i) { return 1u << i; }
using Row = std::array<int, 20>;

struct Graph {
    int n, m;
    std::array<std::vector<int>, 20> adj;
    std::vector<std::pair<int,int>> edges;

    explicit Graph(const std::string& line) {
        n = line.at(0) - 63;
        if (n < 4 || n > 20 || n % 2) throw std::invalid_argument("order");
        m = 3*n/2;
        int pos = 0;
        for (int v = 1; v < n; ++v) for (int u = 0; u < v; ++u, ++pos) {
            int block = line.at(1 + pos/6) - 63;
            if (block < 0 || block >= 64) throw std::invalid_argument("alphabet");
            if (!(block & bit(5 - pos%6))) continue;
            adj[u].push_back(v);
            adj[v].push_back(u);
            edges.emplace_back(u,v);
        }
        if (int(line.size()) != 1 + (pos+5)/6) throw std::invalid_argument("length");
        for (int u = 0; u < n; ++u)
            if (adj[u].size() != 3) throw std::invalid_argument("degree");
    }
};

// A domain of unused labels for each vertex and a mask of unspent differences.
struct Assignment {
    Row label;
    Word available, needed, pending;
    explicit Assignment(const Graph& g) :
        available(bit(g.m+1)-1), needed(available-1), pending(bit(g.n)-1) {
        label.fill(-1);
    }
    bool put(const Graph& g, int v, int a) {
        if (label[v] >= 0) return label[v] == a;
        if (!(available & bit(a))) return false;
        for (int u : g.adj[v]) if (label[u] >= 0) {
            Word cost = bit(std::abs(a - label[u]));
            if (!(needed & cost)) return false;
            needed ^= cost;
        }
        available ^= bit(a);
        pending ^= bit(v);
        label[v] = a;
        return true;
    }
};

Word reverseBits(Word x) {
    x = (x >> 1 & 0x55555555u) | ((x & 0x55555555u) << 1);
    x = (x >> 2 & 0x33333333u) | ((x & 0x33333333u) << 2);
    x = (x >> 4 & 0x0f0f0f0fu) | ((x & 0x0f0f0f0fu) << 4);
    return __builtin_bswap32(x);
}

struct Search {
    const Graph& g;
    Row result{};
    unsigned long long nodes = 0;

    bool visit(const Assignment& s) {
        ++nodes;
        if (!s.pending) {
            if (s.needed) throw std::logic_error("missing distance");
            result = s.label;
            return true;
        }
        // Intersect translations of the remaining distance mask. Exclude
        // the midpoint of two fixed neighbours as it would repeat a distance.
        Word reverse = reverseBits(s.needed);
        std::array<Word,20> domain;
        int size = 32, vertex = -1, score = -1;
        for (int v = 0; v < g.n; ++v) {
            if (s.label[v] >= 0) {
                domain[v] = bit(s.label[v]);
                continue;
            }
            Word allowed = s.available;
            int near[3], count = 0;
            for (int u : g.adj[v]) if (s.label[u] >= 0) {
                int a = s.label[u];
                allowed &= (s.needed << a) | (reverse >> (31-a));
                for (int j = 0; j < count; ++j) {
                    int sum = a + near[j];
                    if (!(sum % 2)) allowed &= ~bit(sum/2);
                }
                near[count++] = a;
            }
            if (!allowed) return false;
            domain[v] = allowed;
            int k = std::popcount(allowed);
            if (k < size || (k == size && count > score)) {
                size = k;
                vertex = v;
                score = count;
            }
        }
        // Compare a vertex branch with possible placements of a missing
        // distance. A singleton branch needs no further comparison.
        int chosen = 0;
        for (Word left = s.needed; left && size > 1;) {
            int d = std::bit_width(left)-1;
            left ^= bit(d);
            int options = 0;
            for (auto [u,v] : g.edges) {
                options += std::popcount((domain[u] << d) & domain[v]);
                options += std::popcount((domain[v] << d) & domain[u]);
                if (options >= size) break;
            }
            if (!options) return false;
            if (options < size) {
                size = options;
                chosen = d;
            }
        }
        if (!chosen) {
            for (Word mask = domain[vertex]; mask; mask &= mask-1) {
                Assignment next = s;
                if (next.put(g, vertex, std::countr_zero(mask)) && visit(next)) return true;
            }
            return false;
        }
        for (int u = 0; u < g.n; ++u) for (int v : g.adj[u]) {
            for (Word mask = (domain[u] << chosen) & domain[v]; mask; mask &= mask-1) {
                int hi = std::countr_zero(mask);
                Assignment next = s;
                if (next.put(g, u, hi-chosen) && next.put(g, v, hi) && visit(next))
                    return true;
            }
        }
        return false;
    }
    Wide solve() {
        for (auto [u,v] : g.edges) {
            Assignment start(g);
            if (!start.put(g,u,0) || !start.put(g,v,g.m) || !visit(start)) continue;
            // Recheck the literal labels before converting to a code.
            Word vertices = 0;
            for (int i = 0; i < g.n; ++i) {
                int a = result[i];
                if (a < 0 || a > g.m || (vertices & bit(a)))
                    throw std::logic_error("bad label");
                vertices |= bit(a);
            }
            std::array<int,31> lo;
            lo.fill(-1);
            for (auto [x,y] : g.edges) {
                int d = std::abs(result[x] - result[y]);
                if (!d || lo[d] >= 0) throw std::logic_error("bad distance");
                lo[d] = std::min(result[x], result[y]);
            }
            Wide code = 0;
            for (int d = 1; d <= g.m; ++d) code = code*(g.m-d+1) + lo[d];
            return code;
        }
        throw std::runtime_error("no witness found");
    }
};

int main() try {
    std::string line;
    unsigned long long rows = 0, worst = 0;
    while (std::getline(std::cin, line)) {
        Graph graph(line);
        Search search{graph};
        Wide code = search.solve();
        std::string hex;
        do {
            hex.push_back("0123456789abcdef"[int(code % 16)]);
            code /= 16;
        } while (code);
        std::reverse(hex.begin(),hex.end());
        std::cout << graph.n << ' ' << hex << '\n';
        ++rows;
        worst = std::max(worst,search.nodes);
    }
    if (!std::cin.eof() || !std::cout.flush() || !rows) return 1;
    std::cerr << "rows " << rows << " max nodes " << worst << '\n';
} catch (const std::exception& err) {
    std::cerr << "produce: " << err.what() << '\n';
    return 1;
}
