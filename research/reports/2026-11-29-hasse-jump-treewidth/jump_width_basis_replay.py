"""Cycle bases and separator routes with prescribed contact edges.

Use bit masks for both vertices and edges, with disjoint indexing schemes.
The graph basis is fixed before choosing any prefix. In particular none of
the small cut tests recomputes a basis in the graph induced by a prefix.
"""

from collections import Counter, deque
from itertools import combinations, product

from jump_width_holes_replay import adjacency, components, literal, neighbourhood
from jump_width_profiles_replay import bits


def paths(adj, labels, root, live):
    """A shortest-path tree represented by the edge set on each root path."""
    known = {root: 0}
    pending = deque([root])
    while pending:
        x = pending.popleft()
        for y in bits(adj[x] & live):
            if y not in known:
                known[y] = known[x] | labels[x | y]
                pending.append(y)
    return known


class Basis:
    def __init__(self, adj):
        self.adj = adj
        self.whole = sum(adj)
        ends = [x | y for x in adj for y in bits(adj[x]) if x < y]
        self.labels = {edge: 1 << j for j, edge in enumerate(ends)}
        self.incident = {v: sum(self.labels[v | u] for u in bits(adj[v])) for v in adj}

        family = set()
        for root in adj:
            walk = paths(adj, self.labels, root, self.whole)
            for x in walk:
                for y in bits(adj[x]):
                    if x < y:
                        row = walk[x] ^ walk[y] ^ self.labels[x | y]
                        if row:
                            family.add(row)

        rank = len(ends) - len(adj) + len(list(components(adj, self.whole)))
        self.pivots = {}
        self.cycles = {}
        self.touch = dict.fromkeys(adj, 0)
        for row in sorted(family, key=lambda z: (z.bit_count(), z)):
            rest, used = self.reduce(row)
            if rest:
                unit = 1 << len(self.cycles)
                self.pivots[rest.bit_length()] = rest, used ^ unit
                self.cycles[unit] = row
                support = 0
                for edge in bits(row):
                    support |= ends[edge.bit_length()-1]
                assert support.bit_count() == row.bit_count()
                for v in bits(support):
                    self.touch[v] |= unit
                if len(self.cycles) == rank:
                    break
        assert len(self.cycles) == rank
        self.load = {}
        for v, mask in self.touch.items():
            union = 0
            for unit in bits(mask):
                union |= self.cycles[unit]
            self.load[v] = union.bit_count()
        self.d = max(self.load.values(), default=0)

    def reduce(self, row):
        used = 0
        while row and row.bit_length() in self.pivots:
            pivot, combo = self.pivots[row.bit_length()]
            row ^= pivot
            used ^= combo
        return row, used

    def xor(self, mask):
        out = 0
        for unit in bits(mask):
            out ^= self.cycles[unit]
        return out

    def check(self, prefix, cut, a, b, stats):
        """Test every pair of contacts at two distinct separator vertices."""
        adj, labels = self.adj, self.labels
        outside = neighbourhood(adj, prefix)
        watch = cut | outside
        affected = 0
        for v in bits(watch):
            affected |= self.touch[v]
        bound = sum(self.load[v] for v in bits(watch))
        assert bound <= self.d * watch.bit_count()
        contacts = {v: list(product(bits(adj[v] & a), bits(adj[v] & b)))
                    for v in bits(cut)}
        assert all(contacts.values())
        stats['full side pairs'] += 1
        for x, y in combinations(contacts, 2):
            for (u, v), (p, q) in product(contacts[x], contacts[y]):
                ring = labels[u | x] | labels[v | x] | labels[p | y] | labels[q | y]
                left = paths(adj, labels, u, a)[p]
                right = paths(adj, labels, v, b)[q]
                # The selected cycle uses exactly four watched incidences.
                cycle = ring | left | right
                rest, mask = self.reduce(cycle)
                assert not rest and self.xor(mask) == cycle
                patch = self.xor(mask & affected)
                assert patch.bit_count() <= bound
                for t in bits(watch):
                    assert patch & self.incident[t] == ring & self.incident[t]
                # Retain only edges of the affected sum. The two paths
                # should be recoverable even if parts of the cycle vanished.
                small = {z: sum(t for t in bits(adj[z] & (a | b))
                                if labels[z | t] & patch)
                         for z in bits(a | b)}
                route_a = paths(small, labels, u, a)[p]
                route_b = paths(small, labels, v, b)[q]
                assert cycle.bit_count() <= (ring | route_a | route_b).bit_count()
                assert (ring | route_a | route_b) & ~patch == 0
                assert 2 + left.bit_count() + right.bit_count() <= bound-2
                stats['prescribed quadruples'] += 1
                stats['changed cycle'] += patch != cycle
                stats['nonempty exterior'] += bool(outside)


def submasks(all_bits):
    mask = all_bits
    while mask:
        yield mask
        mask = (mask-1) & all_bits
    yield 0


def exhaustive():
    stats = Counter()
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            adj = adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1])
            basis = Basis(adj)
            h = literal(adj)
            assert all(c.bit_count() <= h for c in basis.cycles.values())
            stats['graphs'] += 1
            for prefix in (submasks(basis.whole) if n <= 5 else [basis.whole]):
                stats['prefixes'] += 1
                for cut in submasks(prefix):
                    sides = [side for side in components(adj, prefix ^ cut)
                             if neighbourhood(adj, side) & prefix == cut]
                    if len(sides) >= 2:
                        stats['minimal separators'] += 1
                        for a, b in combinations(sides, 2):
                            basis.check(prefix, cut, a, b, stats)
    assert stats['prefixes'] == sum(2**(n*(n+1)//2) for n in range(6)) + 2**15
    assert stats['changed cycle'] and stats['nonempty exterior']
    print('all graphs through six, all subsets as prefixes through five', dict(sorted(stats.items())))


def cylinders():
    stats = Counter()
    for length in (40, 100, 257):
        n = 4*length
        edges = [(j+i, j+(i+1) % 4) for j in range(0, n, 4) for i in range(4)]
        edges.extend((i, i+4) for i in range(n-4))
        adj = adjacency(n, edges)
        basis = Basis(adj)
        assert all(c.bit_count() == 4 for c in basis.cycles.values())
        assert basis.d <= 16
        # Prefixes in layer order only expose neighbours in one layer's
        # worth of positions, even when a layer is partially completed.
        peak = max(neighbourhood(adj, (1 << j)-1).bit_count() for j in range(n+1))
        assert peak == 4
        # List the outside of a long induced rectangle first instead.
        prefix = sum(1 << j for j in range(0, n, 2)) | 2 | (1 << (n-3))
        assert all((adj[z] & prefix).bit_count() == 2 for z in bits(prefix))
        assert list(components(adj, prefix)) == [prefix]
        cut = 2 | (1 << (n-3))
        a, b = components(adj, prefix ^ cut)
        basis.check(prefix, cut, a, b, stats)
        # All pairs of terminals see the two restored routes with lengths
        # summing to the circumference. Omitting the exterior loses even
        # the best possible terminal pair for this diameter bound.
        assert prefix.bit_count() == 2*length + 2
        best = min(max(i+j+2, 2*length-i-j) for i in range(length) for j in range(length))
        assert best == length+1 and best > 2*basis.d
        print('cylinder vertices / D / layer peak / rectangle exterior / best maximum',
              n, basis.d, peak, neighbourhood(adj, prefix).bit_count(), best)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    exhaustive()
    cylinders()
