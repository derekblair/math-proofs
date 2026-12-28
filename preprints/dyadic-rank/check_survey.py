"""Provision the address digits and compact editor on one marked tape."""
from collections import Counter
from itertools import product

from check_capped import service
from check_flat import need, reserve
from check_inplace import span
from check_pages import width
from check_relocate import check_page
from check_spool import Spool, Tape
from check_supply import pack_graph


END = object()


def survey(cells):
    """Advance the frontier by one cell, or two when a new digit is needed."""
    frontier = work = 0
    while True:
        work += 1
        if cells[frontier] is END:
            break
        assert cells[frontier] is None
        frontier += 1
        work += 1
        head = 0
        while cells[head] == 0:
            head += 1
            work += 2
        work += 1
        assert head < frontier
        ok = True
        if cells[head] is None:
            work += 1
            if cells[frontier] is END:
                ok = False
            else:
                assert cells[frontier] is None
                frontier += 1
                work += 1
        if ok:
            cells[head] = 0
            work += 1
        while head:
            head -= 1
            work += 1
            if ok:
                cells[head] = 1
                work += 1
        if not ok:
            break
    assert cells[frontier] is END
    while frontier:
        frontier -= 1
        work += 1
    bias = 0
    while cells[frontier] in (0, 1):
        bias |= cells[frontier] << frontier
        frontier += 1
        work += 2
    return frontier, bias, work+1


def physical(x):
    return x+x.bit_length()


def start(size):
    cells = [None]*size+[END]
    d, bias, cost = survey(cells)
    u = (1 << d)-1-bias
    assert d == u.bit_length() and physical(u) <= size < physical(u+1)
    assert cells[d:] == [None]*(size-d)+[END]
    assert cells[:d] == [1-((u >> i) & 1) for i in range(d)]
    if physical(u) == size:
        assert cost+4*u.bit_count() == 9*u+5*d+2
    else:
        assert size == u+d+1 and bias == 0 and cost == 9*u+4*d+6
    assert cost <= 9*size+2
    return cells, d, bias, u, cost


def capacities():
    """Compare with independently allocated ports and exercise both carry cases."""
    stats = Counter()
    sizes = set(range(2049))
    for a in range(11, 16):
        sizes.update(physical(1 << a)+delta for delta in range(-3, 4))
    for size in sorted(sizes):
        _, d, bias, u, cost = start(size)
        # Widths above d_size can only shrink the payload further.
        widths = range(1+(size if size <= 128 else size.bit_length()))
        assert u == max(min(size-a, (1 << a)-1) for a in widths)
        stats.update(scans=1, failed_carry=size != physical(u), setup=cost,
                     ports=len(widths))
        for m, c in product((0, 1, 3, 7), {0, max(0, u-1), u, u+1, 2**64}):
            z = span(m, c)
            end, columns = reserve(d, bias, m, c)
            assert (end is not None) == (physical(z) <= size)
            assert columns == (2*m.bit_length()+2)*d
            stats.update(guards=1)
    return stats


class Region(Tape):
    """Reuse the editor operations with a head at the end of the counter."""
    def __init__(self, cells, origin):
        super().__init__()
        self.cells, self.origin = cells, origin

    def access(self, i, write=None):
        j = self.origin
        while self.cells[j] in (0, 1) and j < self.origin+i:
            j += 1
            self.work += 3
        self.work += 1
        if self.cells[j] not in (0, 1):
            return 0
        old = self.cells[j]
        if write is not None:
            self.cells[j] = write
            self.work += 1
        return old

    def grow(self, z):
        for j in range(self.origin, self.origin+z):
            assert self.cells[j] is not END
            self.work += 3
            if self.cells[j] is None:
                self.cells[j] = 0
                self.work += 1


def launch(ops, size, stats):
    cells, d, bias, u, cost = start(size)
    prefix = cells[:d]
    pool = Spool(d)
    pool.bias = bias
    pool.tape = Region(cells, d)
    h = 0
    for op in ops:
        if isinstance(op, tuple):
            if pool.insert(*op) is None:
                break
        else:
            pool.drop(op)
        h += 1
        f = span(*need(ops[:h]))
        assert f <= u and all(b in (0, 1) for b in cells[d:d+f])
        assert cells[:d] == prefix and cells[d+f:] == [None]*(size-d-f)+[END]
    full = span(*need(ops))
    assert (h == len(ops)) == (physical(full) <= size)
    w, _ = ops[0]
    saved = pool.read(0, w)
    assert (saved is not None) == (physical(span(1, w)) <= size)
    if saved is not None:
        assert pool.drop(0)
    f = span(*need(ops[:h]))
    assert cells[:d] == prefix and cells[d+f:] == [None]*(size-d-f)+[END]
    check = Counter()
    assert saved == service(d, ops, check, capacity=u)
    assert pool.tape.work+pool.columns == check['charged'] <= check['bound']
    stats.update(runs=1, completed=h == len(ops), first_refused=h == 0,
                 later_refused=0 < h < len(ops), setup=cost, editor=check['charged'])
    return saved


def histories():
    stats = Counter()
    for tail in product(((1, 1), (3, 6), (7, 93), 1, 2, 2**64), repeat=3):
        ops = ((3, 7), *tail)
        for size in range(41):
            launch(ops, size, stats)
    assert all(stats[k] for k in ('completed', 'first_refused', 'later_refused'))
    return stats


def pages():
    stats = Counter()
    for n, p in ((0, 0), (2, 0), (3, 1), (4, 2), (5, 3)):
        rows = [[y for y in reversed(range(n)) if x != y]*2 for x in range(n)]
        w = width(n)
        ops = ((w, pack_graph(rows, p)), (3, 7), (4, 10), 1, (6, 55), 2)
        first, last = physical(span(1, w)), physical(span(*need(ops)))
        assert launch(ops, first-1, stats) is None
        for size in (first, last-1, last):
            saved = launch(ops, size, stats)
            assert saved is not None
            check_page(n, rows, p, saved, stats)
    assert stats['nonzero'] and stats['first_refused'] == stats['completed'] == 5
    assert stats['later_refused'] == 10
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('one tape, two heads', dict(capacities()))
    print('protected words', dict(histories()))
    print('signed pages', dict(pages()))
