"""First differences of the original grid and record production clocks.

The old points need only their signs. The new point needs its full
bit charge. No full proper-core grid or recursive call is simulated.
"""
from functools import lru_cache
from typing import NamedTuple

import check_interpolation as interp
from check_grid import corrections, dimensions, filter_base, grid_interval, groups, valuation
from check_grid_minors import minors_extra
from check_grid_setup import setup_ticks, size_ticks
from check_production import components


class SignCounts(NamedTuple):
    pairs: int
    extra_negative: int
    zero_pairs: int
    last: int

    def negatives(self, G):
        assert G >= self.last
        return self.pairs*G + self.extra_negative - self.zero_pairs


@lru_cache(None)
def signs(h):
    """For every nonzero pair exactly one word is negative. Above last
    every unpaired value is positive. Count exceptions only once per h.
    """
    pairs = extra = zeros = last = 0
    for p, a, b in groups(h):
        pairs += a
        stop = sum(map(abs, p[:-1])) // p[-1]
        last = max(last, stop)
        for t in range(1, stop+1):
            x = interp.at(p, t)
            extra += b*(x < 0)
            zeros += a*(x == 0)
    return SignCounts(pairs, extra, zeros, last)


def endpoint(h, W, t):
    """Return the new point's inspection charge, isolating its O_h(log t)
    remainder after taking out the sign-pair contribution a*(W+2).
    """
    counts = signs(h)
    assert t > counts.last
    remainder = 0
    for p, a, b in groups(h):
        x = interp.at(p, t)
        assert x > 0 and interp.at(tuple(map(abs, p)), t).bit_length() <= W
        remainder += b*x.bit_count() - a*valuation(x)
    return counts.pairs*(W+2) + remainder, remainder


@lru_cache(None)
def fixed(h, n):
    M, c, W, G = dimensions(h, n)
    return setup_ticks(h, n) + filter_base(M, c, W, G)


def production_fixed(h, n):
    _, clean, prepare, sweep, setup, _ = components(h, n)
    return clean + prepare + sweep + setup


class Change(NamedTuple):
    base: int
    extension: int
    new_point: int
    remainder: int

    @property
    def grid(self):
        return self.base + self.extension + self.new_point


def growth(h, n):
    """Delta from n to n+1. The old failure pushes and drains cancel."""
    M, c, W, G = dimensions(h, n)
    r = c+1
    assert dimensions(h, n+1) == (M, c, W+r, G+1)
    assert size_ticks(h, n+1) - size_ticks(h, n) == 2*r+5
    extension = r * signs(h).negatives(G)
    new_point, remainder = endpoint(h, W+r, G+1)
    return Change(fixed(h, n+1)-fixed(h, n), extension, new_point, remainder)


def check_windows():
    """Compare widening with every orientation evaluated separately.
    Include signed and zero exceptions, and the far endpoint at full width.
    """
    checked = 0
    for h in (0, 1, 2):
        M, c, W, G = dimensions(h, 3)
        r = c+1
        counts = signs(h)
        D, B = interp.entries(h)
        negative = 0
        for t in [*range(1, counts.last+2), G, G+1]:
            def table(i, j):
                return D[i][j] + t*B[i][j]

            old, fails = minors_extra(M, c, W, table)
            new, again = minors_extra(M, c, W+r, table)
            assert fails == again
            assert corrections(h, W, t, t, exact=True) == (old, old, fails)
            if t <= counts.last:
                negative += new-old
            else:
                assert fails == 0 and new-old == r*counts.pairs
                assert new == endpoint(h, W+r, t)[0]
            checked += 1
        assert negative == r*counts.negatives(counts.last)
        assert counts.last < dimensions(h, 0)[3]
        for n in (0, 1, 3, 4, 5, 10**6):
            delta = growth(h, n)
            if h == 0:
                assert delta.grid == grid_interval(h, n+1)[0] - grid_interval(h, n)[0]
            else:
                # No enumeration of the common prefix here. Check the
                # final point using a fresh determinant expansion.
                _, _, wide, t = dimensions(h, n+1)
                bits, zeros = minors_extra(M, c, wide, lambda i, j: D[i][j]+t*B[i][j])
                assert zeros == 0 and bits == delta.new_point
    return checked


def predictions():
    """Lean computes the original size timing and its change in width."""
    for h, sizes in [(0, range(6)), (2, range(2, 6))]:
        for n in sizes:
            _, _, W, G = dimensions(h, n)
            yield (f"Sizes h {h} n {n} points {G} bits {W+1} ticks {size_ticks(h, n)} "
                   f"next {size_ticks(h, n+1)}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(f"Checked paired signs, failures and widening at {check_windows()} points.")
    print(*predictions(), sep="\n")
    print(signs(2))
    for n in (3, 4, 5):
        change = growth(2, n)
        print(f"{n} to {n+1}: {change}, grid increase {change.grid}.")
        records = production_fixed(2, n+1) - production_fixed(2, n) + change.grid
        print(f"Record increase excluding recursion: {records}.")
