// Compile against the pinned source. Input is the 80 integers from check.py.
#include "engine.cpp"
#include <array>
#include <cassert>
#include <cfenv>
#include <iostream>

#ifdef NDEBUG
#error Enable assertions for the probe
#endif

using Z = int64_t;
using Row = array<float, 480>;

static Z product(Z x, Z y, Z p) {
    return static_cast<Z>((static_cast<__int128>(x) * y) % p);
}

static void residues(Z p) {
    const double pi = 1.0 / p;
    array<Z, 8> v{0, 1, 2, p / 2, p / 2 + 1, p - 3, p - 2, p - 1};
    for (Z f : v) {
        array<double, 64> x{}, y{};
        for (int j = 0; j < 64; ++j) {
            x[j] = v[j / 8];
            y[j] = v[j % 8];
        }
        axpy(x.data(), y.data(), f, 64, p, pi);
        for (int j = 0; j < 64; ++j) {
            Z z = product(v[j % 8], f, p);
            assert(mulmod(y[j], f, p, pi) == z);
            assert(x[j] == (v[j / 8] - z + p) % p);
        }
        if (f) {
            double inverse = powmod(f, p - 2, p, pi);
            assert(inverse >= 0 && inverse < p && floor(inverse) == inverse);
            assert(product(f, Z(inverse), p) == 1);
        }
    }
}

static void rank_and_sign(const array<double, 80>& primes) {
    const double seed[] = {1.0 / 5003, 1};
    Row b{5003, 0, 5003}, c{0, 1, 1};
    auto verify = [&](Row y, int first = 0, int count = 4) {
        return check({b.data(), c.data()}, y.data(), 465, seed,
                     primes.data() + first, count);
    };
    assert(verify({1, 1, 2}) == 1);
    assert(verify({1, 1, 3}) == 3);
    assert(verify({1, 1, 2}, 0, 0) == 5);
    b = {1, 1};
    c = {1, 2};
    assert(verify({2, 1}) == 4);  // Solution (3, -1).
    assert(verify({1, 1}) == 4);  // Strict sign test declines a zero.

    // Positive solution with determinant exactly the first prime.
    const Z p = Z(primes[0]), M = 1 << 17;
    Z a = (p + M*M - 1) / (M*M), d = p % M, h = (a*M*M + d - p) / M;
    assert(a*M*M - h*M + d == p);
    b = {1, 0, float(a)};
    c = {float(M), 1, float(h)};
    Row third{0, float(M), float(d)}, y{float(M+1), float(M+1), float(a+h+d)};
    const double ones[] = {1, 1, 1};
    for (int first : {0, 1}) {
        int status = check({b.data(), c.data(), third.data()}, y.data(), 465,
                           ones, primes.data() + first, 4);
        assert(status == (first ? 1 : 2));
    }
}

int main() {
    assert(fegetround() == FE_TONEAREST && numeric_limits<double>::digits == 53);
    array<double, 80> primes{};
    for (auto& p : primes) {
        Z n;
        if (!(cin >> n) || n <= (Z(1) << 49) || n >= (Z(1) << 50)) return 2;
        p = n;
        residues(n);
    }
    rank_and_sign(primes);
    Row b{2, 4}, y{1, 2};
    const int ids[] = {1, 0};
    const double guess[] = {0.50000001};
    int result = 0;
    crt(b.data(), y.data(), 1, ids, guess, 1, 480, &result);
    assert(result == 2);
    ++y[1];
    crt(b.data(), y.data(), 1, ids, guess, 1, 480, &result);
    assert(result == 0);
    cout << "Checked residue boundaries, rank, signs and integer identities\n";
}
