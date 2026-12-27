"""Bounded checks of one-pass rows and template selection after packing.

Run with python3 -B. Only the comparison oracles rewind the input or
compile a small template when the directory is empty.
"""
from collections import Counter
from itertools import product

from check_archive import c
from check_controller import retreat
from check_direct import adc, before
from check_joint import check_output, literal
from check_neighbors import charge, jobs, jobs_from_index, up
from check_overlay import check
from check_packed import Packed, prices, transfer
from check_pair import factor
from check_segments import advance
from check_template import dimensions, pattern


def stream(graph, p, stats):
    if not p:
        yield from jobs(graph, 0, 0, stats)
        return
    n = len(graph)
    g = c(n+1)
    marks, spans, data = [n]*n, [(0, 0)]*n, []
    stats['build_bits'] = 5*g*n
    stamp, span = transfer(g, g), transfer(g, 4*g)
    stats['fee'] += 1+n*(stamp+span)
    end = 0
    for x in up(g, 0, n, stats):
        start = end
        stats['fee'] += g+1
        for y in graph[x]:
            assert 0 <= y < n
            stats['raw'] += 1
            stats['fee'] += g+1+stamp+g+1
            if marks[y] == x:
                continue
            marks[y] = x
            data.append(y)
            end = advance(2*g, end)
            assert end == len(data) <= n*n < 1 << (2*g)
            stats['build_bits'] = 4*g*len(spans)+g*(len(marks)+len(data))
            stats['fee'] += stamp+transfer(2*g, g)+2*g
        spans[x] = start, end
        stats['fee'] += 1+span
    stats['arcs'] = end
    stats['index_bits'] = 4*g*n+g*end
    yield from jobs_from_index(n, p, (spans, data), stats)


class Forward(Packed):
    """Use the existing packed reader, but never request code before the guard."""

    def __init__(self, graph, p, stats):
        self.n = n = len(graph)
        self.g = g = c(n+1)
        B = c(n+2)
        self.headers, self.data = [], []
        peak = count = end = 0
        fee = 1
        for x, y, images in stream(graph, p, stats):
            need = 1
            fee += 2*g+2
            for a in images:
                self.data.append(a)
                end = advance(3*g, end)
                need = advance(B, need)
                assert end == len(self.data) < 1 << (3*g)
                assert need <= n+1 < 1 << B
                fee += g+1+transfer(3*g, g)+3*g+B+1
            if before(B, peak, need):
                peak = need
            self.headers.append(((x << g | y) << (3*g)) | end)
            count = advance(2*g, count)
            assert count == len(self.headers) < 1 << (2*g)
            fee += 1+2*(B+1)+transfer(2*g, 5*g)+2*g

        stats.update(hosts=1, packing=fee, pairs=count, images=end, sizing=B+1)
        self.depth = 0
        d = retreat(B, peak)
        if d is None:
            assert peak == count == end == 0 and fee == 1
            stats['skipped'] += 1
            return

        assert count and d+1 == peak
        # Keep even a faulty threshold test from expanding an oversized template.
        if p > 4:
            raise ValueError('Unexpected large template in bounded checks')
        self.blocks = pattern(p)
        fixed, slope, loops = dimensions(p)
        coeff = factor(p, 2)+7
        self.capacity = (n+1)*coeff
        self.width = L = c(self.capacity+1)
        self.depth = fixed+1
        left = d
        while True:
            left = retreat(B, left)
            stats['sizing'] += B+1
            if left is None:
                break
            self.depth = adc(L, self.depth, slope)
            assert self.depth <= self.capacity < 1 << L
            stats['sizing'] += L
        assert self.depth == fixed+1+d*slope
        assert stats['sizing'] == 2*(B+1)+d*(B+1+L)
        self.base = (p+2)*n
        self.cells = self.base+3*p+2
        self.scans, self.visits = count*loops, end*loops
        self.bound = (count+end)*coeff
        self.price = prices(g, B, p, count, end)
        self.length = self.price.length
        assert fee == self.price.packing
        stats.update(templates=1, additions=d, template=fixed+slope+loops)


def materialize(source):
    # A chain must be exhausted before the producer clears its source.
    return [(x, y, tuple(images)) for x, y, images in source]


def checked(graph, p, stats):
    n = len(graph)
    # The producer receives one-shot iterators, even for repeated inputs.
    plan = Forward([iter(row) for row in graph] if p else graph, p, stats)
    m = sum(map(len, graph)) if p else 0
    r, g = c(m+1), c(n+1)
    old, reverse = Counter(), Counter()
    prior = materialize(jobs(graph, p, r, old))
    rev = [row[::-1] for row in graph] if p else graph
    ordered = materialize(jobs(rev, p, r, reverse))
    assert sorted((x, y, sorted(a)) for x, y, a in ordered) == sorted(
        (x, y, sorted(a)) for x, y, a in prior)
    assert stats['raw'] == m
    assert all(stats[k] == old[k] == reverse[k] for k in
               ('arcs', 'walks', 'nodes', 'touched', 'link_reads', 'stops', 'scratch'))
    removed = n*(r+1)+m*(2*transfer(r, g)+2*r+1) if p else 0
    expected = charge(n, p, r, m, stats['arcs'], stats['walks'], stats['nodes'],
                      stats['touched'], stats['images'], stats['stops'])
    assert stats['fee']+removed == old['fee'] == reverse['fee'] == expected
    stats.update(saved=removed, reordered=prior != ordered)
    if p:
        w = stats['walks']
        payload = 5*g*len(plan.headers)+g*len(plan.data)
        reserve = stats['index_bits']+max(g*n, stats['scratch']+payload)
        distinct = stats['arcs']
        bound = 4*g*n+g*distinct+4*g*n+3*g*min(distinct, w)+5*g*(w//p)+g*w
        assert stats['build_bits'] == stats['index_bits'] + g*n
        assert stats['build_bits'] <= reserve <= bound
        assert bound <= 4*g*n+g*m+4*g*n+3*g*min(m, w)+5*g*(w//p)+g*w
        stats.update(reserve=reserve, bound=bound)
    if p > 4:
        assert not ordered and not plan.headers and not stats['templates']
        assert stats['sizing'] == c(n+2)+1
        return plan

    ref = Packed(n, p, ordered, Counter())
    assert (plan.headers, plan.data, plan.depth) == (ref.headers, ref.data, ref.depth)
    assert stats['packing'] == prices(g, c(n+2), p, len(ordered), len(ref.data)).packing
    savings = (ref.width-c(n+2))*(len(ref.data)+2*len(ordered))
    assert ref.price.packing-stats['packing'] == savings
    stats.update(packing_saved=savings)
    if ordered:
        assert plan.price.emission == ref.price.emission and plan.length == ref.length
    else:
        assert stats['sizing'] == c(n+2)+1 and not stats['templates']
    return plan


def tiny():
    stats = Counter()
    for n in range(4):
        edges = list(product(range(n), repeat=2))
        for mask in range(1 << len(edges)):
            graph = [[] for _ in range(n)]
            for i, (x, y) in enumerate(edges):
                if mask >> i & 1:
                    graph[x].append(y)
            for p in range(3):
                local = Counter()
                checked(graph, p, local)
                stats.update(local)
    assert stats['hosts'] == 1593 == stats['skipped']+stats['templates']
    print('tiny directed graphs', stats)


def signed():
    class NoRows:
        def __len__(self):
            return 3

    dense = [[j for j in range(5) if i != j] for i in range(5)]
    inputs = [
        (NoRows(), [[1, -2, 3], [2, 0, -1]]),
        ([[1, 2, 1], [2], []], [[-2, 1, 0], [2, 1, 2], [1, 1, -2]]),
        ([[1, 2, 1, 2], [3], [3, 3], []], [[1, -2, 0, 3], [1, 1, 1, -2],
                                            [0, 1, -1, 2], [2, -1, 3, 0]]),
        # Zero total with opposite nonzero middle pins still needs a solve.
        ([[1, 2], [3], [3], []], [[1]*4, [1]*4, [0, 1, -1, 0]]),
        ([[j for j in range(4) if i != j] for i in range(4)], [[1]*4]*4),
        ([[1], [2], [], []], [[1]*4]*4),
        (dense, [[1]*5]*66),
    ]
    stats = Counter()
    for graph, rows in inputs:
        local = Counter()
        order = range(len(graph))
        plan = checked(graph, len(rows)-2, local)
        if plan.headers:
            if len(rows) == 3 and len(graph) == 4:
                total, exact = literal(graph, order, rows)
                assert total == 0 and (exact[2, 1], exact[2, 2]) == (1, -1)
            if local['pairs'] == 12:
                assert local['images'] == 24 and local['additions'] == 2
            check(graph, order, rows, local, None, lambda *_: plan)
            assert local['initialized'] == plan.depth
            assert local['sweeps'] == local['openings'] == local['reciprocals'] > 0
        else:
            total, exact = literal(graph, order, rows)
            zeros = dict.fromkeys(product(range(len(rows)), order), 0)
            assert total == 0 and all(exact[j] == 0 for j in zeros)
            assert all(sum(zeros[j, a] for a in order) == total for j in range(len(rows)))
            magnitude = max([1]+[abs(v) for row in rows for v in row])
            check_output(zeros, (len(graph)*magnitude)**len(rows), local)
            local.update(entries=len(zeros), row_sums=len(rows))
            assert not local['templates'] and not local['sweeps']
        stats.update(local)
    assert stats['templates'] == 5 and stats['skipped'] == 2 and stats['reordered'] == 3
    assert stats['entries'] == stats['output_words']
    print('signed', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    tiny()
    signed()
