// Refine by the multiset of neighbors' colors. Even a hash collision
// here merely calls for more individualizations. Only relabel a graph
// by a permutation, and merge tables on exact equality alone.
struct Number {
    const Graph& g;
    Graph best;
    // A reverse replay may request every map to the selected numbering.
    std::vector<std::array<unsigned,25>>* maps = nullptr;

    void visit(std::array<unsigned,25> color, int parts) {
        std::array<int,25> order;
        int n = g.size();
        for (int i=0; i<n; ++i) order[i] = i;
        for (;;) {
            std::array<Word,25> key{};
            for (int i=0; i<n; ++i)
                for (Mask m=g[i]; m; m &= m-1)
                    key[i] += Word(1) << (color[first(m)]*3%61);
            auto less = [&](int i, int j) {
                return color[i] == color[j] ? key[i] < key[j] : color[i] < color[j];
            };
            std::sort(order.begin(), order.begin()+n, less);
            std::array<unsigned,25> next{};
            int count = 1;
            for (int i=1; i<n; ++i) {
                count += less(order[i-1],order[i]);
                next[order[i]] = count-1;
            }
            color = next;
            if (count == n) {
                Graph out(n);
                for (int i=0; i<n; ++i)
                    for (Mask m=g[i]; m; m &= m-1)
                        out[color[i]] |= 1u << color[first(m)];
                if (best.empty() || out < best) {
                    best = out;
                    if (maps) maps->clear();
                }
                if (maps && out == best) maps->push_back(color);
                return;
            }
            if (count == parts) break;
            parts = count;
        }
        int start = 0, width = n+1;
        for (int i=0; i<n;) {
            int j = i+1;
            while (j<n && color[order[i]] == color[order[j]]) ++j;
            if (j-i>1 && j-i<width) start = i, width = j-i;
            i = j;
        }
        assert(width <= n);
        for (int j=start; j<start+width; ++j) {
            auto refined = color;
            refined[order[j]] = parts;
            visit(refined, parts+1);
        }
    }
};
