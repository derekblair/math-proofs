"""Check the neighbor index, its two readers and the signed solver.

Run with python3 -B and assertions enabled. Use --small for bounded cases.
Raw widths are supplied to the loader. Only the test harness surveys the
input to choose them.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import chain, product

from check_archive import c
from check_compact import more_cases
from check_controller import retreat
from check_direct import before
from check_joint import cases
from check_linked import follow, linked
from check_overlay import check, exhaustive
from check_packed import Packed, transfer
from check_pair import stress
from check_segments import advance


def charge(n, p, r, m, d, w, pushes, touched, images, kept):
    """Closed form, independent of the counters in the loops."""
    g = c(n+1)
    ids = g+1+n*(2*g+1)
    if not p:
        return 1+ids+n*(1+ids+n*(g+1))
    stamp, span, key = transfer(g, g), transfer(g, 4*g), transfer(2*g, g)
    head, node = transfer(g, 3*g), transfer(2*g, 3*g)
    raw = g+1+2*transfer(r, g)+2*r+1+stamp+g+1
    make = ids+n*(stamp+2*span+g+2+r+1)+m*raw+d*(stamp+key+2*g)
    scan = (n+d)*(span+2*g+1)+(d+w)*(4*g+1+key)
    end = stamp+g+2*head+g+max(g, c(p+1))+2
    return (1+make+ids+n*(1+head+g+1)+scan+w*(2*g+4)
            +pushes*(2*head+node+4*g+1)+touched*(end+stamp+g+1)
            +images*(node+g+1)+kept*(g+1))


def up(width, start, stop, stats):
    assert 0 <= start <= stop < 1 << width
    i = start
    while True:
        stats['fee'] += width+1
        if not before(width, i, stop):
            assert i == stop
            return
        yield i
        i = advance(width, i)
        stats['fee'] += width


def down(width, end, stats):
    assert 0 <= end < 1 << width
    while True:
        i = retreat(width, end)
        stats['fee'] += width+1
        if i is None:
            assert end == 0
            return
        assert i+1 == end
        yield i
        end = i


def build(graph, r, stats):
    n = len(graph)
    g = c(n+1)
    assert n < 1 << g
    marks, spans, data = [n]*n, [(0, 0)]*n, []
    stats['fee'] += n*(transfer(g, g)+transfer(g, 4*g))
    pos = 0
    for x in up(g, 0, n, stats):
        assert x not in marks
        start, end, spool = pos, 0, []
        stats['fee'] += g+1  # Raw row request
        for y in graph[x]:
            assert 0 <= y < n and end == len(spool)
            spool.append(y)
            end = advance(r, end)
            assert end < 1 << r
            stats['fee'] += g+1+transfer(r, g)+r
        stats['fee'] += 1
        stats['raw'] += end
        stats['longest'] = max(stats['longest'], end)
        for j in down(r, end, stats):
            y = spool[j]
            stats['fee'] += transfer(r, g)+transfer(g, g)+g+1
            if marks[y] == x:
                continue
            marks[y] = x
            data.append(y)
            pos = advance(2*g, pos)
            assert pos == len(data) <= n*n < 1 << (2*g)
            stats['fee'] += transfer(g, g)+transfer(2*g, g)+2*g
        spans[x] = start, pos
        stats['fee'] += transfer(g, 4*g)
        assert all((marks[y] == x) == (y in spool) for y in range(n))
    stats['arcs'] = pos
    stats['index_bits'] = 4*g*n+g*pos
    return spans, data


def read(index, x, g, stats):
    spans, data = index
    lo, hi = spans[x]
    assert 0 <= lo <= hi <= len(data)
    stats['intervals'] += 1
    stats['fee'] += transfer(g, 4*g)
    for i in up(2*g, lo, hi, stats):
        stats['fee'] += transfer(2*g, g)
        stats['reads_index'] += 1
        yield data[i]


def jobs(graph, p, r, stats):
    n = len(graph)
    g = c(n+1)
    stats['fee'] += 1
    if not p:
        for x in up(g, 0, n, stats):
            stats['fee'] += 1
            for y in up(g, 0, n, stats):
                stats['fee'] += g+1
                if x != y:
                    yield x, y, ()
        return

    index = build(graph, r, stats)
    # Check all spans again after the last write, including unused rows.
    for x in range(n):
        assert list(read(index, x, g, Counter())) == list(dict.fromkeys(reversed(graph[x])))
    yield from jobs_from_index(n, p, index, stats)


def jobs_from_index(n, p, index, stats):
    """Shared positive-arity sweep. The index fixes both traversal orders."""
    assert p > 0
    g = c(n+1)
    head, node, live = transfer(g, 3*g), transfer(2*g, 3*g), transfer(g, g)
    heads = [0]*n
    stats['fee'] += n*head
    width = max(g, c(p+1))
    for x in up(g, 0, n, stats):
        stats['fee'] += 1
        nodes, touched = [], []
        for a in read(index, x, g, stats):
            for y in read(index, a, g, stats):
                stats['walks'] += 1
                stats['fee'] += 2*g+4
                if a == x or a == y:
                    continue
                d, ptr = divmod(heads[y], 1 << (2*g))
                if not d:
                    assert ptr == 0
                    touched.append(y)
                    stats['fee'] += live+g
                d = advance(g, d)
                assert d <= n
                heads[y] = d << (2*g) | len(nodes)
                nodes.append(a << (2*g) | ptr)
                stats['fee'] += 2*head+node+4*g+1
        assert len(nodes) <= stats['arcs'] and len(touched) == len(set(touched)) <= n
        stats['nodes'] += len(nodes)
        stats['touched'] += len(touched)
        bits = g*(3*n+3*len(nodes)+len(touched))
        stats['scratch'] = max(stats['scratch'], bits)
        for i in down(g, len(touched), stats):
            y = touched[i]
            d, ptr = divmod(heads[y], 1 << (2*g))
            assert 0 < d <= n and ptr < len(nodes)
            heads[y] = 0
            stats['fee'] += live+2*head+g+width+2
            if x != y and not before(width, d, p):
                yield x, y, follow(nodes, d, ptr, g, stats)
        assert not any(heads)
    stats['fee'] += stats['link_fee']


def checked_plan(graph, p, stats):
    # This checker only uses small templates. Test larger thresholds on jobs.
    if p > 4:
        raise ValueError('Use jobs directly for large threshold tests')
    n = len(graph)
    local, old = Counter(), Counter()
    m = sum(map(len, graph)) if p else 0
    r = c(m+1)
    plan = Packed(n, p, jobs(graph, p, r, local), stats)
    ref = Packed(n, p, linked(graph, p, old), Counter())
    assert (plan.headers, plan.data, plan.depth, plan.price) == (
        ref.headers, ref.data, ref.depth, ref.price)
    assert all(local[k] == old[k] for k in
               ('arcs', 'walks', 'nodes', 'touched', 'link_reads', 'stops', 'scratch'))
    d, w = local['arcs'], local['walks']
    assert local['raw'] == m and local['reads_index'] == d+w
    assert local['intervals'] == (n+d if p else 0)
    assert local['link_reads'] == len(plan.data)
    assert local['stops'] == (len(plan.headers) if p else 0)
    fee = charge(n, p, r, m, d, w, local['nodes'], local['touched'],
                 local['link_reads'], local['stops'])
    limit = charge(n, p, r, m, m, w, w, w, w, w//p if p else 0)
    assert local['fee'] == fee <= limit

    # Repeat the full producer with just enough width for the longest row.
    tight = Counter()
    t = c(local['longest']+1)
    short = Packed(n, p, jobs(graph, p, t, tight), Counter())
    assert (short.headers, short.data, short.depth, short.price) == (
        plan.headers, plan.data, plan.depth, plan.price)
    assert fee-tight['fee'] == (r-t)*(n+4*m)
    g = c(n+1)
    if p:
        stage = (n+local['longest'])*g
        gather = local['scratch']+plan.price.bits
        reservation = local['index_bits']+max(stage, gather)
        bound = 4*g*n+g*m+max(g*(n+m), 4*g*n+3*g*min(m, w)+5*g*(w//p)+g*w)
        assert local['longest'] <= min(m, (1 << t)-1)
    else:
        reservation = bound = plan.price.bits
    assert reservation <= bound
    stats.update(local)
    stats.update(previous_fee=old['fee'], fee_limit=limit, tight_fee=tight['fee'],
                 cheaper=tight['fee'] < fee, reservation=reservation, space_limit=bound)
    return plan


def small():
    class NoRows:
        def __len__(self):
            return 5

    assert len(checked_plan(NoRows(), 0, Counter()).headers) == 20
    assert not checked_plan([[], []], 1, Counter()).headers
    graph = [[1, 2, 1], [2], []]
    assert build(graph, 2, Counter()) == ([(0, 2), (2, 3), (3, 3)], [1, 2, 2])
    stats = Counter()
    plan = checked_plan(graph, 1, stats)
    assert (plan.headers, plan.data) == ([129], [1])
    assert (stats['fee'], stats['tight_fee']) == (611, 592)
    assert (stats['index_bits'], stats['reservation'], stats['space_limit']) == (30, 68, 74)
    assert not checked_plan(graph, 2, Counter()).headers
    oversized_thresholds()
    print('zero arity, empty rows, repeated arcs and 9 oversized thresholds passed')


def edge_cases():
    stats = Counter()
    for n in range(4):
        edges = list(product(range(n), repeat=2))
        for mask in range(1 << len(edges)):
            graph = [[] for _ in range(n)]
            for i, (x, y) in enumerate(edges):
                if mask >> i & 1:
                    graph[x].append(y)
            repeated = [row+row[::-1]+row[::2] for row in graph]
            for p in range(n+2):
                checked_plan(graph, p, stats)
                checked_plan(repeated, p, stats)
    assert stats['hosts'] == 5264
    print('loops and repetitions', stats)

    # All ordered pairs of rows on two vertices, up to length four per row.
    rows = [seq for k in range(5) for seq in product(range(2), repeat=k)]
    ordered = Counter()
    for graph in product(rows, repeat=2):
        checked_plan(graph, 1, ordered)
    assert ordered['hosts'] == 961
    print('ordered rows', ordered)

    # Repeated endpoints can require a raw cursor wider than both compact ends.
    for size in (0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 255, 256, 257, 1023, 1024, 1025):
        graph = [[1]*size, [2, 0, 2, 2], []]
        checked_plan(graph, 1, Counter())


def oversized_thresholds():
    # Test the widened comparison before packing. Packed builds a factorial
    # template even for an empty job stream, and here p can be as large as 64.
    for n in (3, 4, 5, 7, 8, 9, 15, 16, 17):
        graph = [list(range(n)) for _ in range(n)]
        checked_plan(graph, 1, Counter())
        g = c(n+1)
        stats = Counter()
        p = 1 << (g+1)
        assert not list(jobs(graph, p, g, stats))
        assert stats['nodes'] == n*(n-1)**2 and stats['touched'] == n*n
        assert not stats['link_reads'] and not stats['stops']
        assert stats['fee'] == charge(n, p, g, n*n, n*n, n**3,
                                      stats['nodes'], n*n, 0, 0)


def signed(inputs):
    stats = Counter()
    for case in inputs:
        local = Counter()
        check(*case, local, None, checked_plan)
        assert local['emission_fee'] == local['sweeps']*local['pass_fee']
        assert local['link_reads'] == local['size_additions']
        stats.update(local)
    assert stats['hosts'] == stats['initializations']
    assert stats['sweeps'] == stats['reciprocals'] == stats['openings']
    assert stats['entries'] == stats['output_words'] and stats['scalings'] == stats['queries']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--small', action='store_true', help='only run bounded regressions')
    args = parser.parse_args()
    small()
    if args.small:
        raise SystemExit(0)
    edge_cases()
    previous = signed(chain(cases(), more_cases()))
    further = signed(stress())
    print('previous', previous)
    print('stress', further)
    print('signed', previous+further)
    exhaustive(checked_plan)
