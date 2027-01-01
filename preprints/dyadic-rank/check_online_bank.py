"""Run positive puts and arbitrary drops without a supplied bit memory."""
from collections import Counter
from itertools import product

from check_bank_growth import Memory, View
from check_flat import need, reserve
from check_pages import width
from check_relocate import check_page, relocate
from check_slab import bits
from check_supply import pack_graph


def move(src, s, d, stats):
    """Both capacities are nondecreasing, so no preflight scan is needed."""
    z = s*d.bit_length()+d
    a = z.bit_length()
    end, columns = reserve(a, 0, s, d)
    assert end == z
    mem = Memory(a)
    dst = mem.lease(0, s, d, Counter())
    stats['expansions'] += mem.requests
    assert dst.end == z and dst.probes == 0
    old = bytes(src.ram)
    before = src.probes
    relocate(src, dst)
    assert src.ram == old
    probes = src.probes-before+dst.probes
    peak = len(src.ram)+mem.peak
    setup = columns+a+1
    assert setup == (2*s.bit_length()+2)*a+a+1
    assert mem.bill == (9*a+11)*len(mem.ram)+(a-2)*mem.requests
    assert probes <= 2*src.end+z and peak <= 2*src.end+3*z
    return dst, probes, setup+mem.bill, peak


def check_reads(pool, live, stats):
    """Read every handle and width through the two capacities plus one."""
    for i in range(pool.m+2):
        w, x = live.get(i, (0, None))
        for v in range(pool.c+2):
            before = pool.probes
            ok = bool(w and w == v)
            assert pool.read(i, v) == (x if ok else None)
            assert pool.probes-before == (i < pool.m)*pool.d + ok*(i*pool.d+v)
            stats['reads'] += 1


def check_image(pool, live, old):
    words = [live.get(j, (0, 0)) for j in range(pool.m)]
    table = b''.join(bits(w, pool.d) for w, _ in words)
    data = b''.join(bits(x, w) for w, x in words)
    assert pool.ram == table+data+old[len(table)+len(data):]


def price(pool):
    z, a = pool.end, pool.a
    provision = (2*pool.m.bit_length()+2)*a+a+1 + (20*a+22)*z
    edit = 3*pool.m*pool.d+2*pool.c
    return provision+5*z+edit, edit


def history(ops, stats):
    pool = View(Memory(0), 0, 0, 0)
    live = {}
    retired = []
    peak = visits = charge = allowance = 0
    for step, op in enumerate(ops, start=1):
        old_span = pool.end
        old_image = bytes(pool.ram)
        before = pool.probes
        scan = moved = setup = 0
        if isinstance(op, tuple):
            w, x = op
            assert w > 0
            # The physical choice uses only the two length scans.
            gap = 0
            while gap < pool.m and pool.length(gap):
                gap += 1
            used = sum(pool.length(i) for i in range(pool.m))
            s, d = max(pool.m, gap+1), max(pool.c, used+w)
            scan = pool.probes-before
            assert scan == (pool.m+min(gap+1, pool.m))*pool.d <= 2*old_span
            assert gap == next(i for i in range(len(live)+1) if i not in live)
            assert used == sum(v for v, _ in live.values())
            if (s, d) != (pool.m, pool.c):
                old = pool
                pool, moved, setup, overlap = move(old, s, d, stats)
                peak = max(peak, overlap)
                assert moved == old.m*(old.d+pool.d)+2*used
                retired.append((old.ram, old_image))
                check_image(pool, live, bytes(len(pool.ram)))
                check_reads(pool, live, stats)
                old_image = bytes(pool.ram)
                stats['growth'] += 1
                stats['handles_only'] += d == old.c
                stats['payload_only'] += s == old.m
                stats['same_port'] += old.a == pool.a
            else:
                stats['reuse'] += 1
            before = pool.probes
            assert pool.insert(w, x) == gap
            tail = sum(v for i, (v, _) in live.items() if i > gap)
            expected = (pool.m+2*(gap+1))*pool.d + 2*tail+w
            live[gap] = op
            stats['puts'] += 1
        else:
            w, _ = live.pop(op, (0, 0))
            assert pool.drop(op) == bool(w)
            expected = (op < pool.m)*pool.d
            if w:
                tail = sum(v for i, (v, _) in live.items() if i > op)
                expected += (op+pool.m+1)*pool.d + 2*tail
            stats['dropped' if w else 'idle'] += 1
        edit = pool.probes-before
        limit = 3*pool.m*pool.d+2*pool.c
        assert edit == expected <= limit
        assert (pool.m, pool.c) == need(ops[:step])
        z, a = pool.end, pool.a
        assert old_span <= z and a == z.bit_length()
        assert len(pool.ram) == (1 << a)-1 and peak <= 5*z
        visits += scan+moved+edit
        charge += scan+moved+edit+setup
        cap = (2*pool.m.bit_length()+2)*a+a+1 + (20*a+22)*z
        bound = 2*old_span+(2*old_span+z)+limit+cap
        assert scan+moved+edit+setup <= bound
        allowance += bound
        assert charge <= allowance and visits <= 8*step*z
        assert allowance <= step*price(pool)[0]
        check_image(pool, live, old_image)
        check_reads(pool, live, stats)
        assert all(ram == saved for ram, saved in retired)
        stats['prefixes'] += 1
    stats.update(traces=1, visits=visits, charge=charge)
    return pool, peak, visits, charge


def signed_history():
    """Read and release the initial page after online moves and slot reuse."""
    stats = Counter()
    for n, p, sparse in product(range(7), range(5), (False, True)):
        rows = [[j for j in reversed(range(n)) if j != i and
                 (not sparse or (2*i+j) % 3)]*2 for i in range(n)]
        w, word = width(n), pack_graph(rows, p)
        ops = [(w, word), (3, 5), (4, 12), 1, (6, 55), 2, 2**64+1, (w+7, 1 << w)]
        pool, _, _, charge = history(ops, stats)
        per_op, edit = price(pool)
        before = pool.probes
        saved = pool.read(0, w)
        assert saved == word and pool.drop(0)
        finish = pool.probes-before
        assert finish <= 2*edit and charge+finish <= len(ops)*per_op+2*edit
        assert pool.read(0, w) is None and pool.read(1, 6) == 55
        assert pool.read(2, w+7) == 1 << w
        check_page(n, rows, p, saved, stats)
        stats['calls'] += 1
    return stats


def main():
    stats = Counter()
    commands = ((1, 0), (1, 1), (2, 3), (5, 21), 0, 1, 4)
    for ops in product(commands, repeat=4):
        history(ops, stats)
    assert stats['handles_only'] and stats['payload_only'] and stats['same_port']
    print('online', dict(stats))
    extra = Counter()
    for w in (7, 8, 15, 16, 31, 32):
        # Reuse a hole and grow the payload while earlier words are live.
        ops = [(w, (1 << w)-1), (1, 1), 0, (w-1, 0), (1, 0), 1,
               (w+1, 1 << w), 2, (2, 3), 0, 1, 2, 2**64+1, (2*w+3, 7)]
        history(ops, extra)
    print('longer histories', dict(extra))
    pool, peak, visits, charge = history([(2, 1), (5, 21), 0, (4, 12)], Counter())
    print('example (m, c, peak, visits, charge)', (pool.m, pool.c, peak, visits, charge))
    print('signed histories', dict(signed_history()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
