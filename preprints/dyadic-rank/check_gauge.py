"""Gauge an initially blank tape, then run the compact editor on the measured port."""
from collections import Counter
from itertools import product

from check_capped import service
from check_flat import need
from check_inplace import span
from check_pages import width
from check_relocate import check_page
from check_spool import Spool
from check_supply import pack_graph


END = object()


def turn(counter):
    """Delay writes to the carried digits until the return trip."""
    head = work = 0
    while True:
        cell = counter[head]
        work += 1
        if cell is END:
            ok = False
            break
        if cell is None or cell == 1:
            counter[head] = 0
            work += 1
            ok = True
            break
        head += 1
        work += 1
    while head:
        head -= 1
        work += 1
        if ok:
            counter[head] = 1
            work += 1
    return ok, work


def digits(counter):
    """Read the output wires for comparison outside the head charge."""
    return [bit for bit in counter if bit is not END and bit is not None]


def value(xs):
    return sum(x << i for i, x in enumerate(xs))


def ripples():
    stats = Counter()
    for a in range(9):
        for d in range(a+1):
            for xs in product((0, 1), repeat=d):
                bits = [*xs, *([None]*(a-d)), END]
                old = bits.copy()
                ok, work = turn(bits)
                ys = digits(bits)
                assert bits == [*ys, *([None]*(a-len(ys))), END]
                assert ok == (d < a or any(xs))
                if ok:
                    assert (1 << len(ys))-1-value(ys) == (1 << d)-value(xs)
                    assert work+4*ys.count(0) == 6+4*xs.count(0)
                else:
                    assert bits == old and work == 3*a+1
                stats.update(turns=1, appended=d < len(ys), refused=not ok)
    return stats


def measure(main, counter):
    head = work = 0
    while True:
        work += 1
        if main[head] is END:
            break
        head += 1
        work += 1
    ok = True
    while head:
        head -= 1
        work += 1
        if ok:
            ok, cost = turn(counter)
            work += cost
    return ok, work


def scout(main, counter):
    """Increment before moving right. A failed turn skips the unread suffix."""
    head = work = 0
    while True:
        work += 1
        if main[head] is END:
            ok = True
            break
        ok, cost = turn(counter)
        work += cost
        if not ok:
            break
        head += 1
        work += 1
    farthest = head
    while head:
        head -= 1
        work += 1
    return ok, work, farthest


def gauge(cap, a, stats):
    main = [None]*cap + [END]
    counter = [None]*a + [END]
    reference = counter.copy()
    old_ok, old_work = measure(main, reference)
    ok, work, farthest = scout(main, counter)
    assert ok == old_ok and counter == reference
    assert farthest == min(cap, (1 << a)-1)
    assert old_work == work+3*(cap-farthest)
    assert main == [None]*cap + [END] and counter[-1] is END
    assert ok == (cap < 1 << a)
    stats.update(scans=1, short_counter=not ok, setup=work,
                 saved=old_work-work, exact_width=a == cap.bit_length())
    if not ok:
        assert counter == [0]*a + [END]
        assert old_work+a == 3*cap+6*((1 << a)-1)+2
        assert work+a == 9*((1 << a)-1)+2
        return None, work
    xs = digits(counter)
    assert len(xs) == cap.bit_length() and value(xs)+cap+1 == 1 << len(xs)
    assert work+4*xs.count(0) == 9*cap+1 and xs.count(0) == cap.bit_count()
    pool = Spool(len(xs))
    pool.bias = value(xs)
    return pool, work


def scans():
    stats = Counter()
    for cap, a in product(range(513), range(11)):
        gauge(cap, a, stats)
    for k in range(10, 15):
        for diff, extra in product((-1, 0, 1), (-1, 0, 1)):
            gauge((1 << k)+diff, k+extra, stats)
    return stats


def launch(ops, cap, a, stats, *, use_prefix=False):
    """Compare the measured run with the independently supplied-capacity service."""
    pool, setup = gauge(cap, a, stats)
    if pool is None:
        if not use_prefix:
            return None
        # A failed forward increment still identifies an addressable prefix.
        pool = Spool(a)
    usable = min(cap, (1 << a)-1)
    assert setup <= 9*usable+2
    assert pool.port == usable.bit_length() and pool.bias+usable+1 == 1 << pool.port
    complete = True
    for op in ops:
        if isinstance(op, tuple):
            if pool.insert(*op) is None:
                complete = False
                break
        else:
            pool.drop(op)
        assert len(pool.tape.right) <= usable
    footprint = span(*need(ops))
    assert complete == (footprint <= cap and footprint.bit_length() <= a)
    w, x = ops[0]
    result = pool.read(0, w)
    if span(1, w) <= cap and span(1, w).bit_length() <= a:
        assert result == x and pool.drop(0)
    else:
        assert result is None and not pool.tape.right
    expected = Counter()
    assert result == service(a=pool.port, ops=ops, stats=expected, capacity=usable)
    cost = pool.columns+pool.tape.work
    assert cost == expected['charged'] <= expected['bound']
    stats.update(completed=complete, first_refused=result is None,
                 later_refused=not complete and result is not None, editor=cost)
    assert cost+setup <= expected['bound']+9*usable+2
    return result


def histories():
    stats = Counter()
    for tail in product(((2, 2), (5, 17), 1, 2**64), repeat=3):
        for cap, delta in product(range(25), (-1, 0, 2)):
            launch(((3, 7), *tail), cap, max(0, cap.bit_length()+delta), stats)
    assert all(stats[k] for k in ('completed', 'short_counter', 'first_refused', 'later_refused'))
    return stats


def signed():
    stats = Counter()
    for n, p in ((0, 0), (2, 1), (3, 1), (4, 2), (5, 3)):
        rows = [[y for y in reversed(range(n)) if y != x]*2 for x in range(n)]
        w = width(n)
        ops = ((w, pack_graph(rows, p)), (4, 7), (3, 6), 1, (6, 55), 2)
        first, last = span(1, w), span(*need(ops))
        for cap in (first-1, first, last-1, last):
            for a in (cap.bit_length()-1, cap.bit_length(), cap.bit_length()+2):
                word = launch(ops, cap, a, stats)
                assert (word is not None) == (cap < 1 << a and first <= cap)
                if word is not None:
                    check_page(n, rows, p, word, stats)
    assert stats['nonzero']
    return stats


def short_counters():
    """Run even on gauge failure and check both exact feasibility inequalities."""
    words, pages = Counter(), Counter()
    for tail in product(((2, 2), (5, 17), 1, 2**64), repeat=3):
        for cap in range(1, 25):
            for a in range(cap.bit_length()):
                launch(((3, 7), *tail), cap, a, words, use_prefix=True)
    assert words['scans'] == words['short_counter']
    assert all(words[key] for key in ('completed', 'first_refused', 'later_refused'))
    for n, p in ((0, 0), (2, 1), (3, 1), (4, 2), (5, 3)):
        rows = [[y for y in reversed(range(n)) if y != x]*2 for x in range(n)]
        w = width(n)
        ops = ((w, pack_graph(rows, p)), (4, 7), (3, 6), 1, (6, 55), 2)
        a = span(*need(ops)).bit_length()
        cap = 1 << a
        short = span(1, w).bit_length()-1
        assert launch(ops, cap, short, pages, use_prefix=True) is None
        for tail in ((), ((2**64, 5), 1)):
            word = launch(ops+tail, cap, a, pages, use_prefix=True)
            assert word is not None
            check_page(n, rows, p, word, pages)
    assert pages['completed'] == pages['first_refused'] == pages['later_refused'] == 5
    assert pages['scans'] == pages['short_counter'] and pages['nonzero']
    return words, pages


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('counter excursions', dict(ripples()))
    print('two finite tapes', dict(scans()))
    print('protected words', dict(histories()))
    print('signed pages', dict(signed()))
    words, pages = short_counters()
    print('usable prefix after overflow', dict(words))
    print('signed pages after overflow', dict(pages))
