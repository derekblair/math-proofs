// Independent stream check for a single minimum branch at 25/68.
// Read one table per line. Minimum roots in a
// tie can have different degrees. Count all ties before choosing a branch.
#ifdef NDEBUG
#error This check requires assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <iostream>
#include <map>
#include <string>

using Table = std::array<unsigned, 25>;

int main(int argc, char** argv) {
    std::string mode = argc == 4 ? argv[3] : "";
    if ((argc != 3 && argc != 4) || (argc == 4 && mode != "--ties" &&
            mode != "--single-degree" && mode != "--priority" && mode != "--low")) {
        std::cerr << "usage: score96 order edges [--ties | --single-degree | --priority | --low]\n";
        return 2;
    }
    int degree = 24-std::stoi(argv[1]), edges = std::stoi(argv[2]);
    assert(4 <= degree && degree <= 7 && 25 <= edges && edges <= 44);
    int best = 2*edges + 2*degree*degree - 10*degree;
    assert(best <= 80);
    bool priority = mode == "--priority" || mode == "--low";
    if (priority)
        assert((degree == 5 || degree == 6) && (best == 78 || best == 80));
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Table previous{};
    std::map<unsigned, unsigned> choices;
    std::map<unsigned, unsigned> histogram;
    unsigned total = 0, unique = 0, retained = 0;
    // The last four branches have the exact balance of RamseyHigh96.
    unsigned minLow = 25, minSurplus = 1000, maxSurplus = 0;
    for (std::string line; std::getline(std::cin, line); ) {
        Table g;
        const char* pos = line.data();
        const char* end = pos+line.size();
        for (auto& x : g) {
            auto read = std::from_chars(pos, end, x);
            assert(read.ec == std::errc() && read.ptr < end && *read.ptr == ' ');
            assert(x < (1u << 25));
            pos = read.ptr+1;
        }
        assert(pos == end && previous < g);
        previous = g;
        int mass = 0, sum = 0, low = 0, minima = 0;
        unsigned degrees = 0;
        unsigned n78 = 0, n80 = 0, surplus = 0;
        for (int v=0; v<25; ++v) {
            int d = __builtin_popcount(g[v]), c = 68;
            assert(d <= 7 && !(g[v] >> v & 1));
            for (unsigned m=g[v]; m; m &= m-1) {
                int w = __builtin_ctz(m);
                assert((g[w] >> v & 1) && !(g[v] & g[w]));
                c -= __builtin_popcount(g[w]);
            }
            int score = 2*c + 2*d*d - 10*d;
            assert(score >= best);
            if (best >= 78) {
                assert(68-c + 5*d <= 29 + d*d);
                n78 += score == 78;
                n80 += score == 80;
                if (score > 82) surplus += score-82;
            }
            if (score == best) {
                degrees |= 1u << d;
                ++minima;
            }
            mass += d;
            sum += score;
            low += score <= 80;
        }
        assert(mass == 136 && sum == 2040 && (degrees >> degree & 1));
        assert(low*(82-best) >= 10);
        if (best >= 78) {
            assert(4*n78+2*n80 == 10+surplus);
            assert(n78+n80 >= 3 && (n78 || n80 >= 5));
            minLow = std::min(minLow, n78+n80);
            minSurplus = std::min(minSurplus, surplus);
            maxSurplus = std::max(maxSurplus, surplus);
        }
        // A minimum on four or seven neighbors is tested in the earlier
        // branches. Among remaining ties, take the higher degree first.
        if (priority && !(degrees & ~96u) && (degrees >> degree) == 1) {
            // Count vertices scoring 78 or 80 on the selected table.
            ++histogram[low];
            if (mode != "--low" || low <= 8) std::cout << line << '\n';
            ++retained;
        }
        bool tied = degrees != (1u << degree);
        if ((mode == "--ties" && tied) || (mode == "--single-degree" && !tied))
            std::cout << line << '\n';
        ++choices[degrees];
        unique += minima == 1;
        ++total;
    }
    assert(std::cin.eof() && total);
    auto& log = mode.empty() ? std::cout : std::cerr;
    log << "order edges tables minimum unique-root "
              << 24-degree << ' ' << edges << ' ' << total << ' ' << best << ' ' << unique << '\n';
    for (auto [mask, count] : choices)
        log << "degree mask " << mask << " tables " << count << '\n';
    if (best >= 78)
        log << "minimum low " << minLow << " surplus " << minSurplus << ' ' << maxSurplus << '\n';
    if (mode == "--low")
        for (auto [n, count] : histogram) log << "low " << n << " tables " << count << '\n';
    if (priority) log << "priority " << retained << '\n';
    std::cout.flush();
    assert(std::cout && log);
}
