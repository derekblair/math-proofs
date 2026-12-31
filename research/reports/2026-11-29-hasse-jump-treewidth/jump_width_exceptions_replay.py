"""Test the contact-component bound with exceptional cycle-basis rows.

All paths use one root in A and one root in B. Distinct A-to-separator
edges may share either endpoint. Even path sums have a private edge for
each selected contact, regardless of cancellation on the B side.
"""

from collections import Counter
from itertools import combinations

from jump_width_basis_replay import Basis, paths, submasks
from jump_width_holes_replay import adjacency, bits, components, neighbourhood


def restricted(basis, edges, side):
    """Graph on the whole side, retaining isolates as singleton components."""
    return {v: sum(u for u in bits(basis.adj[v] & side) if basis.labels[u | v] & edges)
            for v in bits(side)}


def check(basis, bad, prefix, cut, a, b, stats):
    adj, labels = basis.adj, basis.labels
    r = bad.bit_count()
    assert r > 0
    exterior = neighbourhood(adj, prefix)
    watch = cut | exterior
    rows = 0
    for v in bits(watch):
        rows |= basis.touch[v] & ~bad
    union = 0
    for row in bits(rows):
        union |= basis.cycles[row]

    # First test the conclusion directly, including repeated contacts.
    contacts = [(u, x) for x in bits(cut) for u in bits(adj[x] & a)]
    vertices = a & neighbourhood(adj, cut)
    pieces = [c for c in components(restricted(basis, union, a), a) if c & vertices]
    assert len(pieces) <= r+1
    stats['instances'] += 1
    stats['sharp'] += len(pieces) == r+1
    stats['disconnected'] += len(pieces) > 1
    stats['with exterior'] += bool(exterior)
    if len(contacts) < r+2:
        return len(pieces)

    # Each contact chooses the first available neighbour on the B side.
    left = paths(adj, labels, a & -a, a)
    right = paths(adj, labels, b & -b, b)
    routes = {}
    for u, x in contacts:
        v = next(bits(adj[x] & b))
        routes[u, x] = left[u] | labels[u | x] | labels[x | v] | right[v]
    for chosen in combinations(contacts, r+2):
        stats['tuples'] += 1
        stats['repeat A'] += len({u for u, x in chosen}) < r+2
        stats['repeat S'] += len({x for u, x in chosen}) < r+2

        # Enumerate the nonempty even subsets via their last r+1 bits.
        # Test the quotient by projecting actual cycle coordinates.
        for tail in range(1, 1 << (r+1)):
            mask = (tail << 1) | (tail.bit_count() % 2)
            cycle = parity = 0
            selected = []
            for i, (u, x) in enumerate(chosen):
                if mask >> i & 1:
                    cycle ^= routes[u, x]
                    parity ^= u
                    selected.append(u)
            assert cycle
            rest, coeff = basis.reduce(cycle)
            assert not rest and basis.xor(coeff) == cycle
            if coeff & bad:
                continue
            break
        else:
            raise AssertionError('no nonempty even subset avoided the exceptions')

        patch = basis.xor(coeff & rows)
        assert not patch & ~union
        for x in bits(watch):
            assert not (patch ^ cycle) & basis.incident[x]
        # The restricted sum can lose entire arcs, or have no edges if
        # all crossings pair at the very same vertex. Use multiplicities.
        small = restricted(basis, patch, a)
        odd = sum(v for v in small if small[v].bit_count() % 2)
        assert odd == parity
        counts = [sum(bool(v & block) for v in selected)
                  for block in components(small, a)]
        assert all(c % 2 == 0 for c in counts) and max(counts) >= 2
        stats['changed sum'] += patch != cycle
        stats['split support'] += sum(c > 0 for c in counts) > 1
        stats['large dependency'] += len(selected) > 2
    return len(pieces)


def exhaustive():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if code >> j & 1]
            adj = adjacency(n, edges)
            basis = Basis(adj)
            stats['graphs'] += 1
            for prefix in submasks(basis.whole):
                stats['prefixes'] += 1
                for cut in submasks(prefix):
                    if not cut:
                        continue
                    full = [side for side in components(adj, prefix ^ cut)
                            if neighbourhood(adj, side) & prefix == cut]
                    for a, b in combinations(full, 2):
                        for bad in submasks(sum(basis.cycles)):
                            if bad:
                                check(basis, bad, prefix, cut, a, b, stats)
                                check(basis, bad, prefix, cut, b, a, stats)
    assert stats['repeat A'] and stats['repeat S'] and stats['with exterior']
    assert stats['large dependency'] and stats['split support']
    print('all labelled graphs through five, both sides, all nonempty exception sets',
          dict(sorted(stats.items())))


def strip(length, holes, wrap, stats):
    """Cut across all horizontal holes. On a cylinder cut the seam too."""
    height = 3*holes + 2
    names = {}
    for col in range(length):
        for row in range(height):
            if row % 3 == 2 and length//4 <= col < 3*length//4:
                continue
            names[col, row] = len(names)
    edges = []
    for (col, row), i in names.items():
        successor = (col+1) % length if wrap else col+1
        for next_cell in ((successor, row), (col, row+1)):
            if next_cell in names:
                edges.append((i, names[next_cell]))
    adj = adjacency(len(names), edges)
    basis = Basis(adj)
    bad = sum(unit for unit, row in basis.cycles.items() if row.bit_count() > 4)
    assert bad.bit_count() == holes + int(wrap)
    peak = 0
    for mask in basis.touch.values():
        union = 0
        for unit in bits(mask & ~bad):
            union |= basis.cycles[unit]
        peak = max(peak, union.bit_count())
    assert peak <= 16
    cut = sum(1 << i for (col, row), i in names.items()
              if col == length//2 or (wrap and col == 0))
    a, b = components(adj, basis.whole ^ cut)
    assert neighbourhood(adj, a) == neighbourhood(adj, b) == cut
    pieces = check(basis, bad, basis.whole, cut, a, b, stats)
    assert pieces == bad.bit_count() + 1
    print('cylinder' if wrap else 'grid', 'length / height / vertices / exceptions / load / pieces',
          length, height, len(names), bad.bit_count(), peak, pieces)


def exterior_control():
    # Three widely spaced rails joined only at the two ends of a prefix.
    # Disregarding exterior vertices splits all three A contacts, even
    # when a single exceptional square is allowed to pay for one split.
    width = 12
    n = width * 5
    edges = [(i, i+1) for i in range(n) if i % width != width-1]
    edges += [(i, i+width) for i in range(n-width)]
    adj = adjacency(n, edges)
    basis = Basis(adj)
    prefix = sum(1 << i for i in range(n)
                 if i // width % 2 == 0 or i % width in (0, width-1))
    cut = sum(1 << i for i in range(width//2, n, 2*width))
    a, b = components(adj, prefix ^ cut)
    bad = next(bits(basis.touch[1]))
    union = 0
    for v in bits(cut):
        for row in bits(basis.touch[v] & ~bad):
            union |= basis.cycles[row]
    contacts = a & neighbourhood(adj, cut)
    missing = sum(bool(c & contacts) for c in components(restricted(basis, union, a), a))
    actual = check(basis, bad, prefix, cut, a, b, Counter())
    assert actual <= 2 < missing == 3
    print('three rails, with and without exterior', actual, missing)


def main():
    exhaustive()
    exterior_control()
    stats = Counter()
    for args in ((120, 0, True), (80, 1, False), (80, 1, True),
                 (48, 2, False), (48, 2, True), (48, 3, False)):
        strip(*args, stats)
    assert stats['changed sum']
    print('strips', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
