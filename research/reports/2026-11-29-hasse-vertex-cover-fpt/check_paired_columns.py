"""Observe both scans in a multiplication row and all four in a division row.

Pack one ripple into a Python addition. Bit j of the next accumulator
is the digit written by column j, before rewinding. Intersect the digit
masks to count each action word. The pass receives no product, quotient
or duration.
"""
from collections import Counter
from itertools import product

from check_affine import W, counts, run, wide


def stamp(*digits):
    z = 1
    for d in digits:
        z = 5*z + d
    return z


# Read operand, read old accumulator, save operand, save new accumulator.
# Rewind reads the two saved digits, in reverse column order.
COLUMNS = [(stamp(1+b, 1+d, 3+b, 3+z), stamp(1+b, 1+z, 3+b, 3+z))
           for b, d, z in product(range(2), repeat=3)]


def deposit(hist, bins):
    for (forward, back), n in zip(COLUMNS, bins, strict=True):
        if n:
            hist[forward] += n
            hist[back] += n


def add_masks(bins, w, y, d, z, n=1):
    """Add n copies of the low w columns, allowing negative sign extensions."""
    if max(y.bit_length(), d.bit_length(), z.bit_length()) > w:
        mask = (1 << w)-1
        y, d, z = y & mask, d & mask, z & mask

    def ones(x):
        return w-(~x).bit_count() if x < 0 else x.bit_count()

    # Count intersections, then make them disjoint.
    t = ones(y & d & z)
    a, b, c = ones(y & d)-t, ones(y & z)-t, ones(d & z)-t
    u, v, r = ones(y)-a-b-t, ones(d)-a-c-t, ones(z)-b-c-t
    bins[0] += n*(w-u-v-r-a-b-c-t)
    bins[1] += n*r
    bins[2] += n*v
    bins[3] += n*c
    bins[4] += n*u
    bins[5] += n*b
    bins[6] += n*a
    bins[7] += n*t


def signed(w, x):
    if x.bit_length() < w:
        return x
    high = 1 << (w-1)
    return ((x+high) & (2*high-1))-high


def split_row(bins, w, i, y, d, z, n=1):
    """Old and new words are d + (y << i) and z + (y << (i+1)).
    Borrow one from the high part exactly when the low part is negative.
    """
    assert max(y.bit_length(), d.bit_length(), z.bit_length()) < i < w
    add_masks(bins, i, y, d, z, n)
    add_masks(bins, w-i, -int(y < 0), y-(d < 0), 2*y-(z < 0), n)


def multiply(hist, w, x, y):
    """Mul.next to the first clean label, including each empty test."""
    assert w > 0 and signed(w, x) == x and signed(w, y) == y
    bins = [0]*8
    length = (~x if x < 0 else x).bit_length()
    n = w-length
    d = 0
    if x >= 0:
        hist[6] += n
        add_masks(bins, w, y, 0, 0, n)
        i = n
    else:
        # After i leading ones the accumulator is (y << i) - y. Run the
        # ripple until the two pieces no longer overlap.
        p = y.bit_length()+2
        i = min(p, n)
        hist[7] += i
        for _ in range(i):
            z = 2*d+y
            add_masks(bins, w, y, d, z)
            d = z
        end = min(n, w-p)
        if i < end and w > 2*(length+p):
            assert d == (y << i)-y
            # On [i,end) every mask has a constant low and high pattern
            # separated by sign runs. Their lengths vary by +1 and -1.
            # Sum at the endpoints, checking divisibility in every bin.
            twice = [0]*8
            for k in (i, end-1):
                split_row(twice, w, k, y, -y, -y, end-i)
            assert all(t % 2 == 0 for t in twice)
            bins = [v+t//2 for v, t in zip(bins, twice, strict=True)]
            hist[7] += end-i
            d, i = -y, end
            while i < w:
                bit = (x >> (w-1-i)) & 1
                hist[6+bit] += 1
                z = 2*d+(y if bit else 0)
                split_row(bins, w, i, y, d, z)
                d, i = z, i+1
    for k in reversed(range(w-i)):
        bit = (x >> k) & 1
        hist[6+bit] += 1
        z = 2*d+(y if bit else 0)
        add_masks(bins, w, y, d, z)
        d = z
    deposit(hist, bins)
    hist[5] += 2*w+1  # End of each column scan and rewind, final factor test.
    return signed(w, d)


def divide(hist, w, x, y):
    """Div.dispatch to dropR. The comparison also copies both inputs."""
    assert 0 <= x and 0 < y and max(x, y).bit_length() <= w
    bins = [0]*8
    d = q = 0
    high = w-x.bit_length()
    if high:
        hist[6] += high
        hist[stamp(0, 3)] += high
        add_masks(bins, w, y, 0, 0, 2*high)
    for k in reversed(range(w-high)):
        bit = x >> k & 1
        hist[6+bit] += 1
        add_masks(bins, w, y, d, d)
        a = 2*d+bit
        test = a >= y
        hist[stamp(0, 3+test)] += 1
        q = 2*q+test
        z = a-(y if test else 0)
        add_masks(bins, w, y, d, z)
        d = z
    deposit(hist, bins)
    hist[5] += 3*w+1
    return q, d


def check():
    total = 0
    for w in (2, 3, 5, 12, 33, 84, 127):
        limit = min(1 << (w-1), 4)
        for x, y in product(range(-limit, limit), repeat=2):
            for div in (False, True):
                if div and (x < 0 or y <= 0):
                    continue
                h = Counter()
                if div:
                    assert divide(h, w, x, y) == divmod(x, y)
                else:
                    assert multiply(h, w, x, y) == signed(w, x*y)
                assert h == counts(run(div, w, x, y, True)[1]), (w, x, y, div)
                total += 1
    for div, x, y, expected in wide():
        h = Counter()
        if div:
            assert divide(h, W, x, y) == (1, 0)
        else:
            assert multiply(h, W, x, y) == x*y
        assert h == expected
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(check(), "dense comparisons and four full-width comparisons passed.")
