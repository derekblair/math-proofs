// Three private groups X,Y,Z of four, two blanks and the doubles
// YZ, XZ, XY. The mark X is a six. The double YZ meets h blanks.
// A bit in a neighborhood always represents an actual edge.
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Keep the checks enabled"
#endif

using Mask = unsigned;
using Blanks = std::array<Mask, 2>;
using Graph = std::array<Mask, 17>;
constexpr Blanks regular{1, 2};
int sizeOf(Mask s) { return __builtin_popcount(s); }
int first(Mask s) { return __builtin_ctz(s); }

void join(Graph& g, int v, Mask others) {
    g[v] |= others;
    for (; others; others &= others-1) g[first(others)] |= 1u << v;
}

bool independent(const Graph& g, Mask left, int need) {
    if (need == 0) return true;
    while (sizeOf(left) >= need) {
        int i = first(left);
        left &= left-1;
        if (independent(g, left & ~g[i], need-1)) return true;
    }
    return false;
}

using Matrix = std::array<Mask, 4>;
std::vector<Matrix> matrices(Blanks left, Blanks right, Mask hit, bool adjacent, bool tight) {
    std::vector<Matrix> out;
    for (Mask bits = 0; bits < 65536; ++bits) {
        if (tight && sizeOf(bits) != 6) continue;
        Graph g{};
        Matrix rows{};
        bool ok = true;
        for (int i = 0; i < 4; ++i) {
            rows[i] = (bits >> (4*i)) & 15;
            join(g, i, rows[i] << 4);
            for (int j = 0; j < 2; ++j)
                if ((left[j] >> i & 1) && (rows[i] & right[j])) ok = false;
        }
        if (!ok) continue;
        for (int i = 0; i < 2; ++i) join(g, 8+i, left[i] | (right[i] << 4));
        if (adjacent) join(g, 8, 1u << 9);
        // A five-set here could be augmented by the double on this pair.
        if (!independent(g, 1023u & ~(hit << 8), 5)) out.push_back(rows);
    }
    return out;
}

void check(bool adjacent, Blanks z, Mask hit, bool impossible = false) {
    // The first two groups are regular. Swap Y,Z and the two blanks
    // to put the only possible extra private contact in Z at blank 1.
    auto xy = matrices(regular, regular, 0, adjacent, true);
    auto xz = matrices(regular, z, 0, adjacent, true);
    auto yz = matrices(regular, z, hit, adjacent, false);
    int products = 0, tried = 0;
    for (auto a : xy) for (auto b : xz) for (auto c : yz) {
        bool ok = true;
        for (int i = 0; i < 4; ++i)
            for (Mask j = a[i]; j; j &= j-1)
                if (b[i] & c[first(j)]) ok = false;
        if (!ok) continue;
        ++products;
        Graph g{};
        for (int i = 0; i < 4; ++i) {
            join(g, i, (a[i] << 4) | (b[i] << 8));
            join(g, i+4, c[i] << 8);
        }
        for (int i = 0; i < 2; ++i)
            join(g, 12+i, regular[i] | (regular[i] << 4) | (z[i] << 8));
        if (adjacent) join(g, 12, 1u << 13);
        // Each double must meet the opposite group, else all three
        // doubles together with that whole group are independent.
        for (Mask x = 1; x < 16; ++x) for (Mask y = 1; y < 16; ++y)
            for (Mask w = 1; w < 16; ++w) {
                if (sizeOf(hit)+sizeOf(x)+sizeOf(y)+sizeOf(w) > 6) continue;
                if (((hit & 1) && (x & regular[0])) || ((hit & 2) && (x & regular[1]))) continue;
                Graph full = g;
                join(full, 14, x | (hit << 12));
                join(full, 15, y << 4);
                join(full, 16, w << 8);
                ++tried;
                assert(independent(full, (1u << 17)-1, 7));
            }
    }
    if (impossible) assert(products == 0);
    std::cout << adjacent << " " << z[0] << " " << z[1] << " " << hit << " "
              << products << " " << tried << "\n";
}

int main() {
    std::cout << "adjacent Z0 Z1 hit triangle-free-products contact-tests\n";
    check(true, regular, 1);
    check(false, regular, 1, true);
    check(false, regular, 3);
    for (Blanks z : {Blanks{1, 3}, Blanks{1, 6}})
        for (Mask hit : {1u, 2u}) check(false, z, hit);
}
