// One anchor, ignoring the fifth column. Print the possible local sign
// words and translations after checking support of all 81 required pairs.
// Build with C++17 and redirect stdout to a file. Counts go to stderr.
#include <array>
#include <bitset>
#include <iostream>
#include <vector>

namespace {
using namespace std;
using Shift = array<int, 6>;
using Offset = array<int, 12>;
using Cover = bitset<81>;

int mod(int n) { return (n % 3 + 3) % 3; }
int sign(int word, int i) { return (word >> i & 1) ? 1 : -1; }

template<size_t n>
void axpy(array<int,n>& dst, int k, const array<int,n>& src) {
    for (size_t i = 0; i < n; ++i) dst[i] = mod(dst[i] + k * src[i]);
}

// Digits in a cell are a, b, and eps_c*(b + c*eps_U*a) + q_c
// for c=1,2. The constant sign in column 0 has been absorbed locally.
struct Slice {
    array<int,6> common;
    array<array<int,6>,2> side;

    explicit Slice(int word) {
        for (int r = 0; r < 6; ++r) {
            int i = r % 3;
            common[r] = i ? sign(word, 2*(r/3) + i-1) : 1;
            side[0][r] = sign(word, 4+r);
            side[1][r] = sign(word, 10+r);
        }
    }

    // A negative word requests just the linear translation part.
    // Otherwise bits 0,1 choose the two permutations on U up to shifts.
    // Bit 2 orders the slopes up to translation. Bits 3..11 order the
    // pair of occupied symbols on each of the nine side fibers.
    static int digit(int word, const Shift& x, int u, int i, int c) {
        if (c < 0)
            return mod(x[u-1] + (word < 0 ? 0 : sign(word,u-1)*i));
        int j = (i+c*u)%3;
        int t = x[2+c]+x[5]*j;
        if (word >= 0)
            t += sign(word,2)*c*j + u*sign(word,3+3*c+j);
        return mod(t);
    }

    Offset read(int word, const Shift& x) const {
        Offset q{};
        for (int r = 0; r < 6; ++r) {
            int u = 1+r/3, i = r%3;
            int a = digit(word,x,u,i,-1), b = digit(word,x,u,i,0);
            for (int c : {1,2})
                q[2*r+c-1] = mod(digit(word,x,u,i,c) -
                                 side[c-1][r]*(b+c*common[r]*a));
        }
        return q;
    }

    static Cover hits(int word, const Shift& x) {
        Cover mask;
        for (int r = 0; r < 6; ++r) {
            int u = 1+r/3, i = r%3;
            int a = digit(word,x,u,i,-1), b = digit(word,x,u,i,0);
            mask.set(9*r + 3*a + b);
        }
        for (int c = 0; c < 3; ++c) {
            int slope = mod(x[5]+c*sign(word,2));
            mask.set(54+9*c+3*slope+x[2+c]);
        }
        return mask;
    }
};

// Reduce a translation along the image of the six shifts. Carry the
// preimage as well, so every representation of the reduced offset is used.
struct Reduction {
    struct Row { int pivot; Offset image; Shift preimage; };
    vector<Row> basis;
    vector<Shift> kernel = {Shift{}};

    void reduce(Offset& q, Shift& x) const {
        for (const auto& row : basis) {
            int k = q[row.pivot];
            if (!k) continue;
            axpy(q,-k,row.image);
            axpy(x,-k,row.preimage);
        }
    }

    explicit Reduction(const Slice& slice) {
        for (int i = 0; i < 6; ++i) {
            Shift x{};
            x[i] = 1;
            auto q = slice.read(-1,x);
            reduce(q,x);
            int p = 0;
            while (p < 12 && !q[p]) ++p;
            if (p < 12) {
                if (q[p] == 2) { axpy(q,1,q); axpy(x,1,x); }
                basis.push_back({p,q,x});
            } else {
                size_t n = kernel.size();
                for (size_t j = 0; j < n; ++j)
                    for (int k : {1,2}) {
                        auto y = kernel[j];
                        axpy(y,k,x);
                        kernel.push_back(y);
                    }
            }
        }
    }
};

int encode(const Offset& q) {
    int code = 0;
    for (int j : q) code = 3*code+j;
    return code;
}

void check(int s, array<int,7>& ranks, array<int,7>& kept, int& signs) {
    const Slice slice(s);
    const Reduction map(slice);
    size_t rank = map.basis.size();
    ++ranks[rank];
    static array<Cover,531441> cells; // 3^12
    vector<int> touched;
    for (int word = 0; word < 4096; ++word) {
        auto q = slice.read(word,{});
        Shift x{};
        map.reduce(q,x);
        int key = encode(q);
        if (cells[key].none()) touched.push_back(key);
        for (const auto& k : map.kernel) {
            auto y = x;
            axpy(y,1,k);
            cells[key] |= Slice::hits(word,y);
        }
    }
    bool any = false;
    for (int key : touched) {
        if (cells[key].all()) {
            cout << s << ' ' << key << '\n';
            ++kept[rank];
            any = true;
        }
        cells[key].reset();
    }
    signs += any;
}
} // namespace

int main() {
    std::array<int,7> ranks{}, kept{};
    int signs = 0;
    for (int s = 0; s < 65536; ++s) check(s,ranks,kept,signs);
    for (int i = 0; i <= 6; ++i)
        if (ranks[i]) std::cerr << "rank " << i << ", words " << ranks[i]
                                << ", surviving pairs " << kept[i] << '\n';
    std::cerr << "surviving sign words " << signs << '\n';
    return std::cout.flush() ? 0 : 1;
}
