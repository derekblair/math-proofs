// Independent coverage check. Reads only (order, hexadecimal code) rows.
// No graph catalogue, solver, external class count or graph library is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>

using Wide = unsigned __int128;
using Colors = std::array<int,20>;
using Code = std::array<std::uint64_t,3>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}
Wide times(Wide x, Wide y) {
    require(!y || x <= ~Wide(0)/y, "product overflow");
    return x*y;
}
Wide plusChecked(Wide x, Wide y) {
    require(x <= ~Wide(0)-y, "sum overflow");
    return x+y;
}
std::string decimal(Wide x) {
    if (!x) return "0";
    std::string s;
    while (x) {
        s.push_back(char('0' + x%10));
        x /= 10;
    }
    std::reverse(s.begin(),s.end());
    return s;
}
Wide factorial(int n) {
    Wide result = 1;
    for (int i = 2; i <= n; ++i) result = times(result,i);
    return result;
}
Wide choose(int n, int k) {
    return factorial(n) / factorial(k) / factorial(n-k);
}

// Count all simple graphs realizing a specified residual degree sequence.
// a,b,c count remaining vertices with degrees 1,2,3. Zeros can be discarded.
Wide completions(int a, int b, int c) {
    if (a+b+c == 0) return 1;
    static std::map<std::array<int,3>,Wide> memo;
    auto [it,fresh] = memo.emplace(std::array{a,b,c},0);
    if (!fresh) return it->second;
    int d = c ? 3 : b ? 2 : 1;
    if (c) --c;
    else if (b) --b;
    else --a;
    for (int i = 0; i <= a && i <= d; ++i)
        for (int j = 0; j <= b && i+j <= d; ++j) {
            int k = d-i-j;
            if (k > c) continue;
            Wide ways = times(times(choose(a,i),choose(b,j)),choose(c,k));
            Wide tail = completions(a-i+j,b-j+k,c-k);
            it->second = plusChecked(it->second,times(ways,tail));
        }
    return it->second;
}
auto connectedCounts() {
    std::array<Wide,21> result{};
    for (int n = 1; n <= 20; ++n) {
        Wide count = completions(0,0,n);
        for (int k = 1; k < n; ++k) {
            Wide split = times(times(choose(n-1,k-1),result[k]),completions(0,0,n-k));
            require(split <= count, "negative remainder");
            count -= split;
        }
        result[n] = count;
    }
    return result;
}

struct Graph {
    int n;
    std::array<std::array<int,3>,20> adj{};
    Code minimum{};
    Wide multiplicity = 0;

    Graph(int order, const std::string& digits) : n(order) {
        require(n >= 4 && n <= 20 && n%2 == 0, "order");
        int m = 3*n/2;
        Wide number = 0;
        require(!digits.empty() && (digits.size() == 1 || digits[0] != '0'), "encoding");
        for (char c : digits) {
            int x = (c >= '0' && c <= '9') ? c-'0' :
                    (c >= 'a' && c <= 'f') ? c-'a'+10 : -1;
            require(x >= 0, "hex digit");
            number = plusChecked(times(16,number),x);
        }
        std::array<int,31> vertex;
        vertex.fill(-1);
        Colors fill{};
        int next = 0;
        auto index = [&](int a) {
            if (vertex[a] == -1) vertex[a] = next++;
            require(next <= n, "too many endpoints");
            return vertex[a];
        };
        for (int d = m; d >= 1; --d) {
            int radix = m-d+1;
            int a = number % radix;
            number /= radix;
            int u = index(a);
            int v = index(a+d);
            require(fill[u] < 3 && fill[v] < 3, "degree exceeds three");
            adj[u][fill[u]++] = v;
            adj[v][fill[v]++] = u;
        }
        require(!number && next == n, "unused digits or missing endpoints");
        for (int i = 0; i < n; ++i) require(fill[i] == 3, "degree below three");
        unsigned seen = 1;
        for (int i = 1; i < n; ++i)
            for (int v = 0; v < n; ++v) if ((seen >> v) & 1u)
                for (int u : adj[v]) seen |= 1u << u;
        require(std::popcount(seen) == n, "disconnected");
        visit({},1);
    }

    // Equivariant partition refinement. Ties are never broken by a vertex id.
    int refine(Colors& color, int cells) const {
        while (cells < n) {
            Colors sorted{};
            std::array<std::array<int,4>,20> keys{};
            for (int i = 0; i < n; ++i) {
                sorted[i] = i;
                auto [u,v,w] = adj[i];
                keys[i] = {color[i],color[u],color[v],color[w]};
                std::sort(keys[i].begin()+1,keys[i].end());
            }
            std::sort(sorted.begin(),sorted.begin()+n,
                [&](int i, int j) {return keys[i] < keys[j];});
            int last = 0;
            for (int i = 0; i < n; ++i) {
                if (i && keys[sorted[i]] != keys[sorted[i-1]]) ++last;
                color[sorted[i]] = last;
            }
            if (last+1 == cells) break;
            cells = last+1;
        }
        return cells;
    }

    void visit(Colors color, int cells) {
        cells = refine(color,cells);
        if (cells == n) {
            Code code{};
            for (int u = 0; u < n; ++u) for (int v : adj[u]) if (color[u] < color[v]) {
                int pos = color[v]*(color[v]-1)/2 + color[u];
                code[pos/64] |= std::uint64_t(1) << (pos%64);
            }
            if (!multiplicity || code < minimum) {
                minimum = code;
                multiplicity = 1;
            } else if (code == minimum) {
                multiplicity = plusChecked(multiplicity,1);
            }
            return;
        }
        Colors sizes{};
        for (int i = 0; i < n; ++i) ++sizes[color[i]];
        int pick = -1;
        for (int i = 0; i < cells; ++i)
            if (sizes[i] > 1 && (pick == -1 || sizes[i] < sizes[pick])) pick = i;
        require(pick >= 0, "partition");
        for (int v = 0; v < n; ++v) if (color[v] == pick) {
            Colors child = color;
            // Insert the singleton first within its own cell. Descendants
            // of an earlier cell therefore always precede all later cells.
            for (int j = 0; j < n; ++j)
                if (color[j] > pick || (color[j] == pick && j != v)) ++child[j];
            visit(child,cells+1);
        }
    }
};

int main() try {
    auto expected = connectedCounts();
    std::array<std::set<Code>,21> keys;
    std::array<Wide,21> observed{};
    std::string line;
    while (std::getline(std::cin,line)) {
        auto sep = line.find(' ');
        require(sep == 1 || sep == 2, "row format");
        int n = std::stoi(line.substr(0,sep));
        require(std::to_string(n) == line.substr(0,sep), "order format");
        Graph graph(n,line.substr(sep+1));
        require(keys[n].insert(graph.minimum).second, "duplicate class");
        Wide fact = factorial(n);
        require(graph.multiplicity && fact % graph.multiplicity == 0, "group order");
        observed[n] = plusChecked(observed[n],fact/graph.multiplicity);
    }
    require(std::cin.eof(), "read error");
    std::cout << "order classes orbit_sum connected_labeled\n";
    for (int n = 1; n <= 20; ++n) {
        require(observed[n] == expected[n], "incomplete coverage");
        if (expected[n]) std::cout << n << ' ' << keys[n].size() << ' '
            << decimal(observed[n]) << ' ' << decimal(expected[n]) << '\n';
    }
} catch (const std::exception& err) {
    std::cerr << "verify: " << err.what() << '\n';
    return 1;
}
