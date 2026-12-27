"""Check row-local discovery and streaming into the packed signed solver.

Run with python3 -B and assertions enabled. Only the oracle materializes jobs.
Scratch counts cover the heads, linked nodes and touched endpoints.
"""
from collections import Counter
from itertools import chain, product

from check_archive import c
from check_compact import more_cases
from check_controller import retreat
from check_direct import before
from check_discovery import checked_pairs, panel
from check_joint import cases
from check_overlay import check, exhaustive
from check_packed import Packed, transfer
from check_pair import stress
from check_segments import advance
from check_template import compare_programs


def charge(n, p, prep, arcs, walks, nodes, touched, images, kept):
    """Closed form for positive arity, excluding the packed writer."""
    h, g = c(n), c(n+1)
    head = transfer(g, 3*g)
    node = transfer(2*g, 3*g)
    end = transfer(g, g)
    visit = 2*g+4
    push = 2*head+node+4*g+1
    drain = end+g + (2*g+end+2) + 2*head+g+max(g, c(p+1))+2
    read = node+g+1
    return (prep+n*head+1+n*(h+6+g+1)+arcs*(h+4)
            +walks*visit+nodes*push+touched*drain+images*read+kept*(g+1))


def follow(arena, length, ptr, g, stats):
    """Node zero is a real address. Only the length controls the last read."""
    while True:
        remaining = retreat(g, length)
        stats['link_fee'] += g+1
        if remaining is None:
            assert length == ptr == 0
            stats['stops'] += 1
            return
        assert remaining+1 == length
        assert 0 <= ptr < len(arena) < 1 << (2*g)
        a, nxt = divmod(arena[ptr], 1 << (2*g))
        length = remaining
        assert nxt < ptr if length else nxt == 0
        stats['link_reads'] += 1
        stats['link_fee'] += transfer(2*g, 3*g)
        yield a
        ptr = nxt


def linked(graph, p, stats):
    """Yield one job at a time. Its consumer exhausts the chain before resuming."""
    n = len(graph)
    h, g = c(n), c(n+1)
    if not p:
        fee = 1+2*n+n*n*(h+5)
        stats.update(zero=1, fee=fee, fee_limit=fee)
        for x, y in product(range(n), repeat=2):
            if x != y:
                yield x, y, ()
        return

    rows, raw, prep, cap = panel(graph)
    head, node, end = transfer(g, 3*g), transfer(2*g, 3*g), transfer(g, g)
    width = max(g, c(p+1))
    heads = [0]*n
    fee = prep+n*head+1
    arcs = walks = nodes = touched = images = kept = 0
    peak_nodes = peak_touched = peak_bits = 0
    for x in range(n):
        arena, live = [], []
        fee += h+6
        for a in reversed(rows.fetch(x)):
            arcs += 1
            fee += h+4
            for y in reversed(rows.fetch(a)):
                walks += 1
                fee += 2*g+4
                if a == x or a == y:
                    continue
                length, ptr = divmod(heads[y], 1 << (2*g))
                if not length:
                    assert ptr == 0
                    live.append(y)
                    fee += end+g
                else:
                    assert ptr < len(arena)
                length = advance(g, length)
                assert length <= n < 1 << g
                heads[y] = (length << (2*g)) | len(arena)
                arena.append((a << (2*g)) | ptr)
                assert len(arena) <= n*n < 1 << (2*g)
                assert max(heads[y], arena[-1]) < 1 << (3*g)
                fee += 2*head+node+4*g+1

        size, count = len(arena), len(live)
        assert size <= raw and count == len(set(live)) <= min(n, size)
        nodes += size
        touched += count
        peak_nodes = max(peak_nodes, size)
        peak_touched = max(peak_touched, count)
        peak_bits = max(peak_bits, g*(3*n+3*size+count))
        while before(g, 0, count):
            count = retreat(g, count)
            y = live[count]
            fee += 2*g+end+2
            length, ptr = divmod(heads[y], 1 << (2*g))
            assert 0 < length <= n and ptr < size
            heads[y] = 0
            fee += 2*head+g+width+2
            if x != y and not before(width, length, p):
                kept += 1
                images += length
                yield x, y, follow(arena, length, ptr, g, stats)
                assert stats['link_reads'] == images
        fee += g+1
        assert count == 0 and not any(heads)

    fee += stats['link_fee']
    assert arcs <= raw and peak_nodes <= arcs and images <= nodes <= walks
    assert kept == stats['stops'] <= walks//p
    assert fee == charge(n, p, prep, arcs, walks, nodes, touched, images, kept)
    limit = charge(n, p, cap, raw, walks, walks, walks, walks, walks//p)
    reserved = g*(3*n+3*peak_nodes+peak_touched)
    bound = 4*g*n+3*g*min(raw, walks)
    assert fee <= limit and peak_bits <= reserved <= bound
    stats.update(fee=fee, fee_limit=limit, arcs=arcs, walks=walks, nodes=nodes, touched=touched,
                 skipped=nodes-images, peak_nodes=peak_nodes, peak_touched=peak_touched,
                 scratch=peak_bits, separate=reserved, scratch_bound=bound)


def checked_plan(graph, p, stats):
    n = len(graph)
    local, ref = Counter(), Counter()
    plan = Packed(n, p, linked(graph, p, local), stats)
    pairs = checked_pairs(graph, p, ref)
    oracle = Packed(n, p, pairs, Counter())
    assert plan.headers == oracle.headers and plan.data == oracle.data
    assert plan.depth == oracle.depth and plan.price == oracle.price
    assert len(plan.headers) == ref['retained']
    assert len(plan.data) == ref['images'] == local['link_reads']
    if p:
        counts = Counter((x, y) for x, row in enumerate(graph) for a in set(row)
                         for y in set(graph[a]) if a != x and a != y)
        assert local['nodes'] == counts.total()
        assert local['skipped'] == sum(d for (x, y), d in counts.items() if x == y or d < p)
        if all(x not in row for x, row in enumerate(graph)):
            assert local['nodes'] == local['walks']
    assert all(local[key] == ref[key] for key in ('zero', 'arcs', 'walks', 'touched'))
    start = 0
    for word, (x, y, images) in zip(plan.headers, pairs, strict=True):
        key, stop = divmod(word, 1 << (3*plan.g))
        assert divmod(key, 1 << plan.g) == (x, y)
        assert plan.data[start:stop] == list(images)
        start = stop
    assert start == len(plan.data)
    compare_programs(plan, p, pairs)
    stats.update(local)
    stats.update(prior_discovery=ref['discovery'], discoveries=1)
    return plan


def edge_cases():
    class NoRows:
        def __len__(self):
            return 5

    assert len(Packed(5, 0, linked(NoRows(), 0, Counter()), Counter()).headers) == 20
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
    assert stats['hosts'] == stats['discoveries'] == 5264
    print('loops and repetitions', stats)

    # Source 0 has four nodes at four endpoints. Source 2 has five at three.
    local = Counter()
    checked_plan([[1, 2, 3], [2, 3], [0, 1], []], 1, local)
    assert local['scratch'] == 90 and local['separate'] == 93

    # Dense rows force node zero to be read and reuse every touched head.
    # A threshold wider than the count field rejects all chains before a read.
    for n in (3, 4, 5, 7, 8, 9, 15, 16, 17):
        graph = [list(range(n)) for _ in range(n)]
        checked_plan(graph, 1, Counter())
        local = Counter()
        assert not list(linked(graph, 1 << (c(n+1)+1), local))
        assert local['skipped'] == n*(n-1)**2 and not local['link_reads']


def signed(inputs):
    stats = Counter()
    for case in inputs:
        local = Counter()
        check(*case, local, None, checked_plan)
        assert local['emission_fee'] == local['sweeps']*local['pass_fee']
        assert local['link_reads'] == local['size_additions']
        assert local['occupied'] == local['initialized']
        stats.update(local)
    assert stats['hosts'] == stats['discoveries'] == stats['initializations']
    assert stats['sweeps'] == stats['reciprocals'] == stats['openings']
    assert stats['entries'] == stats['output_words'] and stats['scalings'] == stats['queries']
    return stats


def main():
    edge_cases()
    previous = signed(chain(cases(), more_cases()))
    print('previous', previous)
    further = signed(stress())
    print('stress', further)
    print('signed', previous+further)
    exhaustive(checked_plan)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
