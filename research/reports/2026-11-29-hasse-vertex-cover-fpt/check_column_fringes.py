"""Count complete rows on either side of a checked middle cycle.

Exclude the three rows with separate padding checks. These are grouped
word frequencies and give no credit for individual observations.
"""
from collections import Counter

from check_paired_columns import add_masks, deposit, split_row


def leading_ones(bins, w, y, lo, hi):
    """Rows with disjoint low and high patterns after i leading ones.

    The old and new accumulators are (2**i-1)*y and (2**(i+1)-1)*y.
    In the low i columns both reduce to -y. Above that cut the patterns
    are y and 2*y, each reduced by the borrow from below. Only the two
    sign extensions change length, so each bin is affine in i.
    """
    assert y.bit_length()+2 <= lo < hi <= w-y.bit_length()-2
    twice = [0]*8
    for i in (lo, hi-1):
        split_row(twice, w, i, y, -y, -y, hi-lo)
    for j, n in enumerate(twice):
        assert n % 2 == 0
        bins[j] += n//2


def fringes(c, margin):
    """Return frequencies on [1,margin) and [w-margin,w-2) in row units."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    w, x, y = c.w, c.x, c.y
    assert w > 2*margin and margin > max(x.bit_length(), y.bit_length())+2
    assert not c.div or x == y > 0
    left, right = Counter(), Counter()
    a, b = [0]*8, [0]*8
    if x < 0:
        # Only these first few shifts can overlap the low part.
        cut = y.bit_length()+2
        d = y
        for _ in range(1, cut):
            z = 2*d+y
            add_masks(a, w, y, d, z)
            d = z
        leading_ones(a, w, y, cut, margin)
        left[7] = margin-1
        # Stop batching before any high columns can be truncated or
        # the leading ones give way to actual factor digits.
        tail = max(cut, (~x).bit_length())
        leading_ones(b, w, y, w-margin, w-tail)
        right[7] = margin-tail
    else:
        tail = max(2, x.bit_length())
        left[6], right[6] = margin-1, margin-tail
        add_masks(a, w, y, 0, 0, (1+c.div)*left[6])
        add_masks(b, w, y, 0, 0, (1+c.div)*right[6])

    # k is the factor bit about to be consumed. For a negative factor,
    # the unsigned prefix differs from the signed shift by 2**(w-k-1).
    for k in reversed(range(2, tail)):
        prefix = x >> k
        right[6+(prefix & 1)] += 1
        if c.div:
            # Every proper prefix is below the divisor. The comparison
            # copies the old remainder and subtraction shifts in one bit.
            assert 0 <= prefix < y
            add_masks(b, w, y, prefix >> 1, prefix >> 1)
            add_masks(b, w, y, prefix >> 1, prefix)
        elif x < 0:
            split_row(b, w, w-k-1, y, (prefix >> 1)*y, prefix*y)
        else:
            add_masks(b, w, y, (prefix >> 1)*y, prefix*y)

    for hist, bins, n in ((left, a, margin-1), (right, b, margin-2)):
        assert hist.total() == n and sum(bins) == n*w*(1+c.div)
        deposit(hist, bins)
        hist[5] += (2+c.div)*n
        if c.div:
            hist[28] += n
        assert hist.total() == n*c.stride and min(hist.values()) > 0
    return left, right


def dense_check():
    """Compare both strips separately with dense execution and the bit index."""
    from check_affine import expand, run
    from check_column_index import Columns

    cases = steps = 0
    for margin, w in ((6, 13), (9, 24), (13, 33)):
        edge = (1 << (margin-3))-1
        values = sorted(set(range(-7, 8)) | {-edge, 1-edge, edge-1, edge})
        examples = [(False, x, y) for x in values for y in values]
        examples.extend((True, x, x) for x in values if x > 0)
        for div, x, y in examples:
            c = Columns(div, w, x, y)
            words = expand(run(div, w, x, y, dense=True)[1])
            cuts = ((1, margin), (w-margin, w-2))
            for (lo, hi), hist in zip(cuts, fringes(c, margin), strict=True):
                a, b = lo*c.stride, hi*c.stride
                assert hist == Counter(words[a:b]) == Counter(c.word(i) for i in range(a, b))
                steps += b-a
            cases += 1
    return cases, steps


if __name__ == "__main__":
    print("Dense cases and fringe positions", dense_check())
