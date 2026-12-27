"""Test pair discovery from raw rows and feed its output to the measured sweep.

Run with python3 -B and assertions enabled. The dense reference checks the
result separately. Only the discovered lists supply pairs and middle images
to the solver. Charges count the logical schedule, excluding Python overhead.
"""
from collections import Counter, deque
from itertools import chain, product

from check_archive import c
from check_compact import more_cases
from check_joint import cases
from check_overlay import Overlay, check, direct_pairs, emit, exhaustive
from check_pair import stress


class Trie:
    """Fixed-depth little-endian paths. None represents every absent subtree."""

    def __init__(self, height):
        self.height = height
        self.root = None
        self.visits = 0

    def fetch(self, key):
        node = self.root
        for _ in range(self.height):
            self.visits += 1
            if node is not None:
                node = node[key % 2]
            key //= 2
        assert key == 0
        self.visits += 1
        return node

    def write(self, key, value):
        def put(node, k, depth):
            self.visits += 1
            if not depth:
                assert k == 0
                return value
            lo, hi = node or (None, None)
            if k % 2:
                return lo, put(hi, k//2, depth-1)
            return put(lo, k//2, depth-1), hi

        self.root = put(self.root, key, self.height)


def pack(raw, height, mask=None):
    """Route.pack folds from the right, preserving the last occurrence."""
    seen, keys = Trie(height), deque()
    for y in reversed(raw):
        valid = mask is None or mask.fetch(y)
        if not seen.fetch(y) and valid:
            seen.write(y, True)
            keys.appendleft(y)
    # Even the unconditional mask pass reserves one target read per entry.
    fee = seen.visits + len(raw)*(height+2)
    return seen, keys, fee


def panel(graph):
    n = len(graph)
    height = c(n)
    rows = Trie(height)
    mask, _, cost = pack(range(n), height)
    raw = 0
    for x in reversed(range(n)):
        _, keys, fee = pack(graph[x], height, mask)
        rows.write(x, keys)
        raw += len(graph[x])
        cost += fee + 1
    cost += rows.visits
    limit = (n+raw)*(3*(height+1)+1) + n*(height+2)
    assert cost <= limit
    return rows, raw, cost, limit


def enough(images, p):
    """Inspect at most the first p list cells."""
    it = iter(images)
    for _ in range(p):
        if next(it, None) is None:
            return False
    return True


def discover(graph, p, stats):
    n = len(graph)
    h = c(n)
    if p == 0:
        fee = 1 + 2*n + n*n*(h+5)
        stats.update(zero=1, discovery=fee, discovery_limit=fee)
        return [(x, y, ()) for x in range(n) for y in range(n) if x != y]

    rows, raw, cost, limit = panel(graph)
    found = []
    arcs = walks = touched = 0
    for x in range(n):
        events = []
        for a in rows.fetch(x):
            arcs += 1
            events.extend((a, y) for y in rows.fetch(a))
        walks += len(events)
        buckets, live = Trie(h), deque()
        for a, y in reversed(events):
            if a == x or a == y:
                continue
            old = buckets.fetch(y)
            if old is None:
                live.appendleft(y)
                old = deque()
            old.appendleft(a)
            buckets.write(y, old)
        assert len(live) == len(set(live)) <= len(events)
        touched += len(live)
        for y in live:
            images = buckets.fetch(y)
            assert images and len(images) == len(set(images))
            if x != y and enough(images, p):
                found.append((x, y, images))
    assert arcs <= raw and len(found) <= touched <= walks
    fixed = 1 + n*(h+6) + walks*(4*(h+1)+8)
    test = 2*(h+1)+p+6
    fee = cost + fixed + arcs*(h+4) + touched*test
    cap = limit + fixed + raw*(h+4) + walks*test
    assert fee <= cap
    stats.update(raw=raw, arcs=arcs, walks=walks, touched=touched,
                 panel=cost, panel_limit=limit, discovery=fee, discovery_limit=cap)
    return found


def checked_pairs(graph, p, stats):
    local = Counter()
    pairs = discover(graph, p, local)
    direct = {(x, y): set(images) if p else set() for x, y, images in direct_pairs(graph, p)}
    assert len(pairs) == len(direct)
    assert {(x, y): set(images) for x, y, images in pairs} == direct
    if p:
        walks = sum(sum(a in row for row in graph)*len(set(graph[a])) for a in range(len(graph)))
        touched = {(x, y) for x, row in enumerate(graph) for a in set(row)
                   for y in set(graph[a]) if a != x and a != y}
        assert local['arcs'] == sum(len(set(row)) for row in graph)
        assert local['walks'] == walks
        assert local['touched'] == len(touched)
        assert sum(len(images)+1 for _, _, images in pairs) <= 2*walks
    stats.update(local)
    stats.update(discoveries=1, retained=len(pairs), images=sum(len(a) for _, _, a in pairs))
    return pairs


def plan(graph, p, stats):
    result = Overlay(graph, p, stats, checked_pairs(graph, p, stats))

    def nodes(tree):
        if isinstance(tree, int) or len(tree) == 1:
            return 1
        return 1+nodes(tree[1])+nodes(tree[2])

    records = sum(nodes(tree)+1 for tree in result.trees)
    assert records <= result.length+len(result.trees)
    stats.update(tree_records=records)
    return result


def edge_cases():
    """Include loops, repeated arcs, empty rows and unattainable thresholds."""
    class NoRows:
        def __len__(self):
            return 5

    assert len(discover(NoRows(), 0, Counter())) == 20
    # The last occurrence of 2 follows that of 1. Both reach 4, then 3.
    graph = [[2, 1, 2], [3, 4, 3], [4, 3], [], []]
    pairs = discover(graph, 2, Counter())
    assert [(x, y, list(a)) for x, y, a in pairs] == [(0, 4, [1, 2]), (0, 3, [1, 2])]
    forest = plan(graph, 2, Counter())
    loads = [k for op, _, _, k in emit(forest.trees[0], forest.base)
             if op == 'mul' and k < forest.base]
    assert loads[:4] == [0, 9, 12, 11]
    stats = Counter()
    for n in range(4):
        edges = list(product(range(n), repeat=2))
        for mask in range(1 << len(edges)):
            graph = [[] for _ in range(n)]
            for i, (x, y) in enumerate(edges):
                if (mask >> i) & 1:
                    graph[x].append(y)
            repeated = [row+row[::-1]+row[::2] for row in graph]
            for p in range(n+2):
                checked_pairs(graph, p, stats)
                checked_pairs(repeated, p, stats)
    assert stats['discoveries'] == 2*(2+2*3+16*4+512*5)
    print('loops and repetitions', stats)


def main():
    edge_cases()
    for name, inputs in [('previous', chain(cases(), more_cases())), ('stress', stress())]:
        stats = Counter()
        for case in inputs:
            check(*case, stats, None, plan)
        assert stats['discoveries'] == stats['hosts'] == stats['initializations']
        assert stats['retained'] == stats['pairs']
        assert stats['sweeps'] == stats['reciprocals'] == stats['openings']
        assert stats['entries'] == stats['output_words']
        print(name, stats)
    exhaustive(plan)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
