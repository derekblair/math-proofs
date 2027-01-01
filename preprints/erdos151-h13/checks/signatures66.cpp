// Read RamseyLocal66Spoke[0-9]*.lean directly. Enumerate independent
// sets and pack missed-set signatures without the restoration generator.
#ifdef NDEBUG
#error This check requires assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

using Mask = unsigned;
using Word = std::uint64_t;
using Signature = std::vector<Word>;
using Indices = std::vector<unsigned>;

struct Search {
    static constexpr Mask universe = (1u << 25) - 1;
    std::array<Mask, 25> adj{};
    std::array<std::vector<Mask>, 8> sets;
    std::vector<Mask> rows;
    std::vector<Signature> missed;
    unsigned best = 0;

    // Add vertices in increasing order. A maximal independent set
    // has the whole graph as its closed neighborhood.
    void list(Mask later, Mask taken, Mask covered) {
        int size = __builtin_popcount(taken);
        assert(size <= 7);
        sets[size].push_back(taken);
        if (covered == universe) rows.push_back(taken);
        while (later) {
            unsigned v = __builtin_ctz(later);
            later &= later-1;
            list(later & ~adj[v], taken | (1u << v), covered | (1u << v) | adj[v]);
        }
    }

    bool compatible(unsigned a, unsigned b) const {
        for (unsigned w = 0; w < missed[a].size(); ++w)
            if (missed[a][w] & missed[b][w]) return false;
        return true;
    }

    // At equality, every row meeting the test in one point must retain
    // that point. Count each forced bit just once per row.
    std::array<Mask, 8> selected{};
    std::uint64_t tested = 0;
    std::map<unsigned, unsigned> costs;

    void inspect() {
        ++tested;
        std::array<Mask, 8> need{};
        for (int j = 7; j >= 1; --j)
            for (Mask s : sets[j]) {
                int total = j;
                for (Mask r : selected) total += !(s & r);
                if (total > 8) return;
                if (total == 8)
                    for (unsigned i = 0; i < selected.size(); ++i)
                        if (__builtin_popcount(s & selected[i]) == 1) need[i] |= s & selected[i];
            }
        unsigned cost = 0;
        for (Mask bits : need) cost += __builtin_popcount(bits);
        ++costs[cost];
        assert(cost >= 55);
    }

    static constexpr unsigned words = 16;
    using Pool = std::array<Word, words>;
    std::vector<Pool> adjacent;
    Indices pool;
    unsigned width = 0;

    // Greedily group candidates into classes of mutually incompatible
    // rows. A packing uses at most one item per class.
    // If we need more items than classes, branch only on the leftovers.
    void search(Pool candidates, unsigned depth, bool test) {
        if (!test) best = std::max(best, depth);
        if (test && depth == 8) {
            inspect();
            return;
        }
        Pool left = candidates;
        for (unsigned color = depth; color < (test ? 7 : best); ++color) {
            Pool avail = left;
            bool used = false;
            for (unsigned w = 0; w < width; ++w)
                while (avail[w]) {
                    used = true;
                    unsigned i = 64*w + __builtin_ctzll(avail[w]);
                    left[w] &= ~(Word(1) << (i%64));
                    avail[w] &= avail[w]-1;
                    for (unsigned j = w; j < width; ++j) avail[j] &= ~adjacent[i][j];
                }
            if (!used) return;
        }
        for (unsigned w = 0; w < width; ++w)
            while (left[w]) {
                unsigned i = 64*w + __builtin_ctzll(left[w]);
                left[w] &= left[w]-1;
                candidates[w] &= ~(Word(1) << (i%64));
                Pool next{};
                unsigned n = 0;
                for (unsigned j = 0; j < width; ++j) {
                    next[j] = candidates[j] & adjacent[i][j];
                    n += __builtin_popcountll(next[j]);
                }
                if (depth + 1 + n <= (test ? 7 : best)) continue;
                if (test) selected[depth] = rows[pool[i]];
                search(next, depth+1, test);
            }
    }

    unsigned empty = 0, distinct = 0;

    void run(std::string digits, unsigned edges=66) {
        std::replace(digits.begin(), digits.end(), ',', ' ');
        std::istringstream input(digits);
        unsigned mass = 0;
        for (auto& row : adj) {
            input >> row;
            assert(input && row <= universe);
            mass += __builtin_popcount(row);
        }
        input >> std::ws;
        assert(input.eof() && mass == 2*edges);
        for (unsigned i = 0; i < adj.size(); ++i)
            for (unsigned j = 0; j < adj.size(); ++j)
                if (adj[i] & (1u << j))
                    assert(i != j && (adj[j] & (1u << i)) && !(adj[i] & adj[j]));
        list(universe, 0, 0);
        assert(!sets[7].empty());
        missed.assign(rows.size(), Signature((sets[7].size()+63)/64));
        for (unsigned i = 0; i < rows.size(); ++i) {
            for (unsigned j = 0; j < sets[7].size(); ++j)
                if (!(rows[i] & sets[7][j])) missed[i][j/64] |= Word(1) << (j%64);
            pool.push_back(i);
            if (compatible(i, i)) ++empty;
        }
        std::vector<unsigned> size(rows.size());
        for (unsigned i = 0; i < rows.size(); ++i)
            for (Word w : missed[i]) size[i] += __builtin_popcountll(w);
        std::sort(pool.begin(), pool.end(), [&](unsigned i, unsigned j) { return size[i] < size[j]; });
        width = (pool.size()+63)/64;
        assert(width <= words);
        adjacent.resize(pool.size());
        Pool full{};
        for (unsigned i = 0; i < pool.size(); ++i) {
            full[i/64] |= Word(1) << (i%64);
            for (unsigned j = 0; j < i; ++j)
                if (compatible(pool[i],pool[j])) {
                    adjacent[i][j/64] |= Word(1) << (j%64);
                    adjacent[j][i/64] |= Word(1) << (i%64);
                }
        }
        search(full, 0, false);
        distinct = best;
        if (!empty && best < 8) return;
        // Apply the additional pair condition. Every row has size at
        // most seven, so a required union of nine excludes repeats.
        for (unsigned i = 0; i < pool.size(); ++i)
            for (unsigned j = 0; j < i; ++j)
                if (__builtin_popcount(rows[pool[i]] | rows[pool[j]]) < 9) {
                    adjacent[i][j/64] &= ~(Word(1) << (j%64));
                    adjacent[j][i/64] &= ~(Word(1) << (i%64));
                }
        best = 0;
        search(full, 0, false);
        if (edges == 66 && best >= 8) search(full, 0, true);
    }
};

// Independent upper bound on every output from a 17-vertex core.
// Here the pair-union condition rules out repeats even when a
// signature is empty. Use all maximal sizes, with no length budget.
int check17() {
    std::map<unsigned,unsigned> maxima;
    unsigned n = 0;
    for (std::string line; std::getline(std::cin, line); ) {
        Search s;
        s.run(line, 68);
        ++maxima[s.best];
        ++n;
    }
    assert(std::cin.eof() && n == 2505);
    for (auto [size,count] : maxima)
        std::cout << "packing bound " << size << " tables " << count << std::endl;
    assert(maxima.rbegin()->first < 8);
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--only17") return check17();
    std::map<unsigned, unsigned> histogram, exceptions, combined, unions, costs;
    unsigned count = 0;
    std::uint64_t tested = 0;
    for (int k = 1; k < argc; ++k) {
        std::ifstream in(argv[k]);
        assert(in);
        unsigned before = count;
        std::string line;
        while (std::getline(in, line)) {
            if (line.rfind("def table", 0) != 0) continue;
            assert(std::getline(in, line));
            auto a = line.find('['), b = line.find(']');
            assert(a < b && b < line.size());
            Search s;
            s.run(line.substr(a+1, b-a-1));
            if (s.empty || s.distinct >= 7)
                std::cout << "candidate " << count << ' ' << s.empty << ' ' << s.distinct << '\n';
            if (s.empty) ++exceptions[s.distinct];
            else ++histogram[s.distinct];
            ++combined[s.distinct];
            if (s.empty || s.distinct >= 8) ++unions[s.best];
            for (auto [cost, n] : s.costs) costs[cost] += n;
            tested += s.tested;
            ++count;
            if (count % 1000 == 0) std::cerr << count << '\n';
        }
        assert(in.eof() && before < count);
    }
    // The complete family is required. Missing a shard, or discarding the
    // exceptional table because its signature is nonempty, must fail.
    using Counts = std::map<unsigned, unsigned>;
    assert(count == 21493);
    assert((combined == Counts{{4,60}, {5,17591}, {6,3764}, {7,13}, {8,65}}));
    assert((exceptions == Counts{{8,64}}));
    assert((unions == Counts{{7,64}, {8,1}}));
    assert(tested == 1 && (costs == Counts{{55,1}}));
    std::cout << "tables " << count << '\n';
    for (auto [size, n] : combined)
        std::cout << "distinct maximum " << size << " tables " << n << " without empty "
                  << histogram[size] << " with empty " << exceptions[size] << '\n';
    for (auto [size, n] : unions)
        std::cout << "exceptional union maximum " << size << " tables " << n << '\n';
    std::cout << "eight-row selections tested " << tested << '\n';
    for (auto [cost, n] : costs)
        std::cout << "forced " << cost << " selections " << n << '\n';
}
