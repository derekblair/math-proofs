// Search for a partial colouring. The verifier checks all output separately.
#include <algorithm>
#include <cassert>
#include <climits>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;
using Row = vector<int>;
using Graph = vector<Row>;
static mt19937 gen(104);

// Try to colour one more vertex. Its neighbours of the same colour become
// exceptions and cannot immediately return to the displaced colour.
// Weight each exception by n plus the size of the resulting subproblem.
static Row solve(const Graph& g, int k) {
    int n = g.size(), best = INT_MAX;
    Row witness;
    if (!n) return {};
    assert(k > 0);
    auto cost = [&](int x) { return n + int(g[x].size()); };
    for (int trial = 0; trial < (k == 7 ? 16 : 3); ++trial) {
        Graph price(n, Row(k)), ban = price;
        Row colour(n, k), free(n);
        iota(free.begin(), free.end(), 0);
        int last = 0;
        for (int step = 1; step <= (k == 7 ? 50000 : 5000); ++step) {
            int debt = 0;
            for (int x : free) debt += cost(x);
            if (debt < best) {
                best = debt;
                witness = colour;
                last = step;
                if (!best) return witness;
            }
            if (step - last > (k == 7 ? 30000 : 2000)) break;
            int low = INT_MAX, ties = 0, x = -1, c = -1;
            for (int i : free) for (int a = 0; a < k; ++a) {
                int delta = price[i][a] - cost(i);
                if (delta > low || (ban[i][a] > step && debt + delta >= best)) continue;
                if (delta < low) { low = delta; ties = 0; }
                if (gen() % ++ties == 0) { x = i; c = a; }
            }
            if (x < 0) continue;
            int size = free.size();
            *find(free.begin(), free.end(), x) = free.back();
            free.pop_back();
            for (int i : g[x]) {
                if (colour[i] == c) {
                    colour[i] = k;
                    free.push_back(i);
                    for (int j : g[i]) price[j][c] -= cost(i);
                    ban[i][c] = step + gen() % 10 + size * 3 / 5;
                }
                price[i][c] += cost(x);
            }
            colour[x] = c;
        }
    }
    return witness;
}

static void array_json(const Row& v) {
    cout << '[';
    for (size_t i = 0; i < v.size(); ++i) cout << (i ? "," : "") << v[i];
    cout << ']';
}

static void tree(const vector<string>& adj, const Row& ids, int k) {
    int n = ids.size();
    Graph g(n);
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j)
        if (adj[ids[i]][ids[j]] == '1') g[i].push_back(j);
    Row colour = solve(g, k), exceptions;
    for (int i = 0; i < n; ++i) {
        if (colour[i] == k) exceptions.push_back(i);
        else for (int j : g[i]) assert(colour[i] != colour[j]);
    }
    cout << '[';
    array_json(colour);
    cout << ',';
    array_json(exceptions);
    cout << ",[";
    bool first = true;
    for (int i : exceptions) {
        if (!first) cout << ',';
        first = false;
        Row sub;
        for (int j : g[i]) sub.push_back(ids[j]);
        tree(adj, sub, k-1);
    }
    cout << "]]";
}

int main() {
    int n;
    if (!(cin >> n) || n <= 0 || n > 1024) return 1;
    vector<string> adj(n);
    for (auto& row : adj) if (!(cin >> row) || int(row.size()) != n) return 1;
    Row ids(n);
    iota(ids.begin(), ids.end(), 0);
    tree(adj, ids, 7);
    cout << '\n';
}
