"""Read back a protected word after completion or the first refused put."""
from collections import Counter
from itertools import product

from check_flat import need
from check_inplace import span
from check_pages import width
from check_relocate import check_page
from check_slab import bits
from check_spool import Spool
from check_supply import pack_graph


def contacts(start, count, write=False):
    """Sum the one-head excursion costs for consecutive in-range contacts."""
    return 3*count*(2*start+count-1)//2 + count*(1+write)


def image(pool, live):
    words = [live.get(i, (0, 0)) for i in range(pool.m)]
    table = b''.join(bits(w, pool.d) for w, _ in words)
    payload = b''.join(bits(x, w) for w, x in words)
    assert len(table) == pool.base and len(payload) <= pool.c
    return table+payload


def service(a, ops, stats, *, capacity=None):
    """Use list sizing for the cut and a word dictionary for all live contents."""
    assert isinstance(ops[0], tuple) and 0 not in ops
    w, word = ops[0]
    cap = (1 << a)-1 if capacity is None else capacity
    ends = [span(*need(ops[:j])) for j in range(len(ops)+1)]

    def guard(slots):
        return (2*slots.bit_length()+2)*a

    live, pool = {}, Spool(a, capacity=capacity)
    tape = pool.tape
    h = 0
    for op in ops:
        if isinstance(op, tuple):
            old = bytes(tape.right), tape.writes, tape.growth
            work, columns = tape.work, pool.columns
            gap = next(i for i in range(len(live)+1) if i not in live)
            result = pool.insert(*op)
            if result is None:
                break
            assert result == gap
            live[gap] = op
        else:
            assert pool.drop(op) == (op in live)
            live.pop(op, None)
        h += 1
        assert not tape.left and len(tape.right) == ends[h] <= cap
        assert bytes(tape.right).startswith(image(pool, live))
    else:
        work, columns = tape.work, pool.columns

    failed = h < len(ops)
    assert h == max(j for j, z in enumerate(ends) if z <= cap)
    assert failed == (ends[-1] > cap)
    assert failed == ((ends[-1]+pool.bias).bit_length() > a)
    assert (h > 0) == (w+w.bit_length() <= cap)
    m, c = need(ops[:h])
    f, d = ends[h], c.bit_length()
    q, p = 3*f+2, 3*m*d+2*c
    limit = q*h*(4*f+p)+3*h*f+f
    assert (pool.m, pool.c, pool.d) == (m, c, d)
    assert work <= limit and columns <= h*guard(h)
    allowance = limit+h*guard(h)
    if failed:
        assert ends[h] <= cap < ends[h+1] and isinstance(ops[h], tuple)
        scans = contacts(0, d*min(m, gap+1)) + contacts(0, d*m)
        assert old == (bytes(tape.right), tape.writes, tape.growth)
        assert pool.base == m*d
        assert tape.work-work == scans <= q*2*m*d
        assert pool.columns-columns == guard(max(m, gap+1)) <= guard(m+1)
        allowance += q*2*m*d+guard(m+1)
        stats['skipped'] += len(ops)-h-1
    total = tape.work+pool.columns
    assert not tape.left and total <= allowance
    stats.update(runs=1, completed=not failed, full=f == cap, precheckout=total,
                 charged=total, bound=allowance)
    if not h:
        assert total == guard(1) and not tape.right and tape.work == 0
        stats['first_refused'] += 1
        return None

    # The release moves only the live suffix. Bits beyond it remain stale.
    old = bytes(tape.right)
    saved = pool.read(0, w)
    assert saved == word and pool.drop(0)
    del live[0]
    rest = image(pool, live)
    assert not tape.left and bytes(tape.right) == rest + old[len(rest):]
    assert len(tape.right) == f
    suffix = len(rest)-pool.base
    checkout = tape.work+pool.columns-total
    read = contacts(0, d)+contacts(pool.base, w)
    drop = contacts(0, d)+contacts(0, pool.base)+contacts(0, d, True)
    move = contacts(pool.base+w, suffix)+contacts(pool.base, suffix, True)
    exact = (m+3)*d+2*(w+suffix)-w
    first_contacts = (m+3)*d+2*c-w
    assert d+w+(m+2)*d+2*suffix == exact <= first_contacts <= 2*p
    assert checkout == read+drop+move <= q*exact
    assert tape.work+pool.columns <= allowance+q*first_contacts
    stats.update(later_refused=failed, survivors=len(live), checkout=checkout,
                 after_refusal=failed and bool(live), charged=checkout, bound=q*first_contacts)

    # Extra probes for diagnostics are outside the service charge.
    for i in range(m+1):
        size, value = live.get(i, (0, None))
        for v in {0, w, size, size+1}:
            assert pool.read(i, v) == (value if v == size else None)
    return saved


def histories():
    stats = Counter()
    tails = ((1, 0), (3, 6), (7, 93), 1, 2, 2**64)
    for w in range(1, 4):
        for x, ops, a in product(range(1 << w), product(tails, repeat=3), range(6)):
            service(a, ((w, x), *ops), stats)
    assert stats['first_refused'] and stats['after_refusal'] and stats['full']
    return stats


def signed():
    """Decode the returned pages and compare signed pins with literal injections."""
    stats = Counter()
    edits = ((3, 5), (4, 12), 1, (6, 55), 2, 2**64)
    cases = [*product(range(5), range(4)), (5, 3)]
    for (n, p), sparse in product(cases, (False, True)):
        rows = [[y for y in reversed(range(n)) if x != y and
                 (not sparse or (x+2*y) % 3)]*2 for x in range(n)]
        w = width(n)
        cmds = ((w, pack_graph(rows, p)), *edits)
        first = span(1, w).bit_length()
        enough = span(*need(cmds)).bit_length()
        assert service(first-1, cmds, stats) is None
        # A failed put after hole reuse must not consume the following drop.
        for a, tail in ((enough, ()), (enough, ((2**64, 1), 1))):
            saved = service(a, cmds+tail, stats)
            assert saved is not None
            check_page(n, rows, p, saved, stats)
    assert stats['completed'] == stats['first_refused'] == stats['after_refusal']
    assert stats['nonzero']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('protected words', dict(histories()))
    example = Counter()
    assert service(4, ((2, 1), (5, 21), 1, (4, 12), (2, 3), 1), example) == 1
    print('15-cell example', dict(example))
    print('signed pages', dict(signed()))
