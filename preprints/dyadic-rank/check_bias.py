"""Check biased reservation against the usable cell count at two port widths."""
from collections import Counter
from itertools import product

from check_capped import service
from check_flat import need, reserve
from check_inplace import span
from check_pages import width
from check_relocate import check_page
from check_supply import pack_graph


def guards():
    """Test every usable size at widths zero through six, including large operands."""
    stats = Counter()
    for a in range(7):
        for cap, m, c in product(range(1 << a), (*range(7), 2**64), (*range(12), 2**64)):
            bias = (1 << a)-1-cap
            end, columns = reserve(a, bias, m, c)
            size = m*c.bit_length()+c
            assert end == (bias+size if size <= cap else None)
            assert columns == (2*m.bit_length()+2)*a
            stats.update(tests=1, admitted=end is not None, exact=size == cap,
                         short_by_one=size == cap+1, zero_width=a == 0)
    return stats


def compare(ops, cap, stats):
    """Three extra port bits change only the guard columns on attempted puts."""
    slope = 0
    for j, op in enumerate(ops, 1):
        if isinstance(op, tuple):
            m, c = need(ops[:j])
            slope += 2*m.bit_length()+2
            if span(m, c) > cap:
                break
    a = cap.bit_length()
    small, large = Counter(), Counter()
    word = service(a, ops, small, capacity=cap)
    assert word == service(a+3, ops, large, capacity=cap)
    for key in ('completed', 'first_refused', 'later_refused', 'skipped', 'checkout', 'survivors'):
        assert small[key] == large[key]
    assert large['charged'] == small['charged']+3*slope
    stats.update(small)
    stats.update(large)
    return word


def histories():
    stats = Counter()
    for first in ((1, 0), (2, 3), (5, 21)):
        for tail in product(((1, 1), (4, 10), 1, 2**64), repeat=3):
            for cap in range(28):
                compare((first, *tail), cap, stats)
    assert stats['first_refused'] and stats['after_refusal'] and stats['completed']
    return stats


def signed():
    """Check the two exact thresholds and their one-cell-short predecessors."""
    stats = Counter()
    for n, p in ((0, 0), (3, 1), (4, 2), (5, 3)):
        rows = [[y for y in reversed(range(n)) if y != x]*2 for x in range(n)]
        w = width(n)
        ops = ((w, pack_graph(rows, p)), (3, 5), (2, 1), 1, (6, 55), 2)
        first, last = span(1, w), span(*need(ops))
        assert compare(ops, first-1, stats) is None
        for cap in (first, last-1, last):
            word = compare(ops, cap, stats)
            assert word is not None
            check_page(n, rows, p, word, stats)
    assert stats['completed'] == stats['first_refused'] == stats['after_refusal']
    assert stats['nonzero']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('biased guards', dict(guards()))
    print('protected words', dict(histories()))
    print('signed pages', dict(signed()))
