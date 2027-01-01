// Independent cross-check of the final compatibility search in Sections 684-685.
// Pass the RamseyLocal75Spoke*.lean files on the command line. No generator,
// graph numbering code, or output from replay74.cpp is used here.
#ifdef NDEBUG
#error This check requires assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using VertexSet = unsigned;
using Table = std::array<VertexSet, 26>;
using Signature = std::vector<std::uint64_t>;

struct Search {
    static constexpr unsigned universe = (1u << 26) - 1;
    Table adj{};
    std::vector<VertexSet> rows, sevens;
    int best = 0;

    // Every independent set has a unique increasing enumeration. It is
    // maximal exactly when its closed neighborhood covers the graph.
    void list(VertexSet later, VertexSet taken, VertexSet covered) {
        assert(__builtin_popcount(taken) <= 7);
        if (covered == universe) {
            rows.push_back(taken);
            if (__builtin_popcount(taken) == 7) sevens.push_back(taken);
        }
        while (later) {
            unsigned v = __builtin_ctz(later);
            later &= later-1;
            list(later & ~adj[v], taken | (1u << v), covered | (1u << v) | adj[v]);
        }
    }

    // Search disjoint sets of missed sevens directly, without building a
    // compatibility graph. The remaining suffix removes all reorderings.
    static bool disjoint(const Signature& a, const Signature& b) {
        for (std::size_t i = 0; i < a.size(); ++i)
            if (a[i] & b[i]) return false;
        return true;
    }

    void pack(const std::vector<const Signature*>& available, int depth) {
        best = std::max(best, depth);
        std::vector<const Signature*> next;
        for (std::size_t i = 0; i + (best-depth) < available.size(); ++i) {
            next.clear();
            for (std::size_t j = i+1; j < available.size(); ++j)
                if (disjoint(*available[i], *available[j])) next.push_back(available[j]);
            pack(next, depth+1);
        }
    }

    int run(std::string digits) {
        std::replace(digits.begin(), digits.end(), ',', ' ');
        std::istringstream input(digits);
        unsigned mass = 0;
        for (auto& row : adj) {
            input >> row;
            assert(input && row <= universe);
            mass += __builtin_popcount(row);
        }
        input >> std::ws;
        assert(input.eof() && mass == 150);
        for (unsigned i = 0; i < adj.size(); ++i)
            for (unsigned j = 0; j < adj.size(); ++j)
                if (adj[i] & (1u << j)) {
                    assert((adj[j] & (1u << i)) && !(adj[i] & adj[j]));
                }
        list(universe, 0, 0);
        assert(!sevens.empty());
        std::vector<Signature> missed(rows.size(), Signature((sevens.size()+63)/64));
        std::vector<const Signature*> candidates;
        for (std::size_t i = 0; i < rows.size(); ++i) {
            for (std::size_t j = 0; j < sevens.size(); ++j)
                if (!(rows[i] & sevens[j])) missed[i][j/64] |= std::uint64_t(1) << (j%64);
            assert(!disjoint(missed[i], missed[i]));
            candidates.push_back(&missed[i]);
        }
        pack(candidates, 0);
        assert(1 <= best && best < 7);
        return best;
    }
};

int main(int argc, char** argv) {
    std::array<unsigned, 7> histogram{};
    unsigned count = 0;
    for (int k = 1; k < argc; ++k) {
        std::ifstream in(argv[k]);
        assert(in);
        std::string line;
        while (std::getline(in, line)) {
            if (line.rfind("def table", 0) != 0) continue;
            assert(line.find(" : Good Next.NoSeven :=") != std::string::npos);
            std::getline(in, line);
            auto a = line.find('['), b = line.find(']');
            assert(a < b && b < line.size());
            Search s;
            int best = s.run(line.substr(a+1, b-a-1));
            ++histogram[best];
            if (best == 6) {
                std::cout << "six";
                for (auto mask : s.adj) std::cout << ' ' << mask;
                std::cout << '\n';
            }
            ++count;
            if (count % 1000 == 0) std::cerr << count << '\n';
        }
    }
    std::cout << "tables " << count << " maxima";
    for (auto h : histogram) std::cout << ' ' << h;
    std::cout << '\n';
    assert(count == 23409 && histogram[4] == 17484 && histogram[5] == 5924 && histogram[6] == 1);
}
