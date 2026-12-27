"""Generate and apply compression commands on the current masks and ports.

An adjacency map predicts the commands for comparison only. Check every
update against integer substitution, including disabled ports, and compare
the final live forest with the transition audit's contraction routine.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from random import Random


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


gather, reference, score = map(load, ("gather", "transition", "score"))
equal, switch = gather.equal, gather.switch
wires, value = gather.wires, gather.value


def command_price(v, m, d):
    """Selection gates in one round, even after all candidates disappear."""
    incident = m*(2*(2*d+1)+2)
    count = m*(6*d+1+5*(d+1))
    eligible = v*(incident+count+6*(d+1)+3)
    strongest = incident+m+m*(m*(6*(d+1)+3)+2)
    return eligible+v*(1+3*d)+strongest+m*(1+3*d)


def update_price(v, m, d):
    masks = (v+m)*(2*d+4)
    opposite = 2*m*3*d + (2*d+1+3*d)
    ports = 2*m*(2*d+2+3*d)
    return masks+opposite+ports


def price(v, m, d):
    return m+v*(command_price(v, m, d)+update_price(v, m, d))


def commands(vertices, terminals, tree):
    """Choose from live adjacency lists. A tied score favors the larger ID."""
    adjacent = {x: {} for x in vertices}
    for i, (x, y, _, _) in tree.items():
        assert x != y
        adjacent[x][i], adjacent[y][i] = y, x
    while True:
        eligible = (x for x, neighbors in adjacent.items()
                    if x not in terminals and len(neighbors) <= 2)
        x = min(eligible, default=None)
        if x is None:
            return
        neighbors = adjacent.pop(x)
        if not neighbors:
            yield x, None
            continue
        i = max(neighbors, key=lambda j: (tree[j][2], tree[j][3], j))
        y = neighbors.pop(i)
        del adjacent[y][i]
        for j, z in neighbors.items():
            assert z != y
            adjacent[y][j], adjacent[z][j] = z, y
        yield x, i


def incidence(g, name, kept, ports):
    return [g.both(on, g.either(equal(g, ports[2*i], name), equal(g, ports[2*i+1], name)))
            for i, on in enumerate(kept)]


def least(g, d, mask):
    """Select the smallest enabled ID, with a distinct absent encoding."""
    enabled, word = 0, [0]*d
    for i in reversed(range(len(mask))):
        enabled = g.either(enabled, mask[i])
        word = switch(g, mask[i], wires(d, i), word)
    return enabled, word


def choose(g, d, vertices, kept, ports, protected, scores):
    m = len(kept)
    eligible = []
    for x, live in enumerate(vertices):
        mask = incidence(g, wires(d, x), kept, ports)
        degree = gather.below(g, mask, wires(d, m))
        small = g.wins(wires(d+1, min(2, m)), degree)
        eligible.append(g.both(g.both(live, g.xor(protected[x], 1)), small))
    enabled, name = least(g, d, eligible)
    incident = [g.both(enabled, hit) for hit in incidence(g, name, kept, ports)]
    strongest = []
    for i, a in enumerate(scores):
        beaten = 0
        for j, b in enumerate(scores):
            # Larger identifiers win ties, the opposite of the scan order.
            test = g.wins(b, a) if j > i else g.wins(a, b)
            better = g.xor(test, int(j <= i))
            beaten = g.either(beaten, g.both(incident[j], better))
        strongest.append(g.both(incident[i], g.xor(beaten, 1)))
    assert sum(strongest) == int(any(incident))
    return (enabled, name), least(g, d, strongest)


def erase(g, mask, present, name):
    hits = [g.both(present, equal(g, name, wires(len(name), j))) for j in range(len(mask))]
    return hits, [g.both(old, g.xor(hit, 1)) for old, hit in zip(mask, hits, strict=True)]


def step(g, d, vertices, kept, ports, vertex, occurrence):
    """Command fields have separate presence bits. An idle has both clear."""
    _, vertices = erase(g, vertices, *vertex)
    hits, kept = erase(g, kept, *occurrence)
    left = right = [0]*d
    for j in reversed(range(len(hits))):
        left = switch(g, hits[j], ports[2*j], left)
        right = switch(g, hits[j], ports[2*j+1], right)
    other = switch(g, equal(g, left, vertex[1]), right, left)
    ports = [switch(g, g.both(occurrence[0], equal(g, old, vertex[1])), other, old)
             for old in ports]
    return vertices, kept, ports


def compress(d, v, edges, keep, passed, terminals, vertices, tree, stats):
    g = score.Signed()
    m = len(edges)
    protected = [int(j in terminals) for j in range(v)]
    scores = [[flag]+wires(d, rank) for _, _, rank, flag in edges]
    # Fan out the loss test, then gate each retained occurrence exactly once.
    present = [passed]*v
    kept = g.mask(passed, keep)
    assert g.count == m
    stats["initial gates"] += g.count
    assert present == [j in vertices for j in range(v)]
    assert kept == [j in tree for j in range(m)]
    expected = [x for e in edges for x in e[:2]]
    ports = [wires(d, x) for x in expected]
    live, ids = set(vertices), set(tree)
    redirects = Counter()
    log = list(commands(vertices, terminals, tree))
    assert len(log) <= v
    for k in range(v):
        start = g.count
        vertex, occurrence = choose(g, d, present, kept, ports, protected, scores)
        chosen = g.count
        present, kept, ports = step(g, d, present, kept, ports, vertex, occurrence)
        assert chosen-start == command_price(v, m, d)
        assert g.count-chosen == update_price(v, m, d)
        stats["command gates"] += chosen-start
        stats["update gates"] += g.count-chosen

        x, i = log[k] if k < len(log) else (None, None)
        assert vertex == (x is not None, wires(d, 0 if x is None else x))
        assert occurrence == (i is not None, wires(d, 0 if i is None else i))
        if x is not None:
            live.remove(x)
            incident = [j for j in ids if x in expected[2*j:2*j+2]]
            if i is None:
                assert not incident
                stats["isolates"] += 1
            else:
                assert i in incident and len(incident) <= 2
                if len(incident) == 2:
                    a, b = (edges[j][2:] for j in incident)
                    if a == b:
                        assert i == max(incident)
                        stats["degree-two ties"] += 1
                    elif a[0] == b[0]:
                        assert edges[i][3] == 1
                        stats["flag decisions"] += 1
                a, b = expected[2*i:2*i+2]
                y = b if a == x else a
                assert y in live
                stats["first port" if a == x else "second port"] += 1
                ids.remove(i)
                for j, z in enumerate(expected):
                    if z == x:
                        expected[j] = y
                        if j//2 in ids:
                            redirects[j] += 1
                        elif j//2 != i:
                            stats["disabled redirects"] += 1
        assert present == [j in live for j in range(v)]
        assert kept == [j in ids for j in range(m)]
        assert list(map(value, ports)) == expected
    assert g.count == price(v, m, d)
    stats["compression runs"] += 1
    stats["compression gates"] += g.count
    stats["commands"] += len(log)
    stats["idle rounds"] += v-len(log)
    stats["live redirects"] += sum(redirects.values())
    stats["repeated ports"] += sum(count > 1 for count in redirects.values())
    ends = [(value(ports[2*j]), value(ports[2*j+1])) for j in range(m)]
    return present, kept, ends, g.count


def check(d, v, edges, keep, passed, terminals, stats):
    """On rejection keep all original port words, with both masks empty."""
    m = len(edges)
    assert m == len(keep) and max(v, m) < 2**d
    assert all(0 <= x < v for e in edges for x in e[:2])
    assert all(0 <= r < 2**d and low in (0, 1) for _, _, r, low in edges)
    vertices = set(range(v)) if passed else set()
    tree = {i: edge for i, edge in enumerate(edges) if passed and keep[i]}
    if not passed:
        stats["rejected runs"] += 1
        stats["rejected with retained edges"] += any(keep)
    present, kept, ends, gates = compress(d, v, edges, keep, passed, terminals, vertices, tree, stats)
    reference.contract(vertices, terminals, tree, Counter())
    assert present == [x in vertices for x in range(v)]
    assert {i: (*ends[i], *edges[i][2:]) for i in range(m) if kept[i]} == tree
    return present, kept, ends, gates


def small():
    stats = Counter()
    for v in range(4):
        pairs = list(combinations(range(v), 2))
        for choices in product((0, 1, 2), repeat=len(pairs)):
            # A retained pair has either orientation. Omit the triangle.
            keep = [c != 0 for c in choices]
            if sum(keep) == 3:
                continue
            for tied in (False, True):
                edges = [(*(p if choices[i] != 2 else p[::-1]), 0 if tied else v-i, 1)
                         for i, p in enumerate(pairs)]
                for bits in product((0, 1), repeat=v):
                    terminals = {x for x, bit in enumerate(bits) if bit}
                    check(v.bit_length(), v, edges, keep, True, terminals, stats)
    # The same port on occurrence 0 moves through three consecutive names.
    chain = [(3, 0, 0, 0), (0, 1, 2, 1), (2, 1, 2, 1), (2, 4, 2, 1)]
    _, kept, ends, _ = check(3, 5, chain, [1]*4, True, {3, 4}, stats)
    assert kept == [1, 0, 0, 0] and ends == [(3, 4), (4, 4), (4, 4), (4, 4)]
    present, kept, ends, _ = check(3, 5, chain, [1]*4, False, {3, 4}, stats)
    assert not any(present) and not any(kept) and ends == [e[:2] for e in chain]
    assert stats["rejected with retained edges"] == 1
    # Both orders of the low score bit, ties, the highest rank and disabled
    # parallel records. The sole candidate and the first occurrence have ID 0.
    for r, s in product(range(4), repeat=2):
        for low, other in product((0, 1), repeat=2):
            edges = [(1, 0, r, low), (1, 0, 3, 1), (0, 2, s, other)]
            _, kept, _, _ = check(2, 3, edges, [1, 0, 1], True, {1, 2}, stats)
            assert kept == [(r, low) <= (s, other), 0, (r, low) > (s, other)]
    # Degree three excludes the central vertex. All commands must be idle
    # despite live occurrences at the default vertex word zero.
    star = [(0, x, 1, 1) for x in (1, 2, 3)]
    _, kept, _, _ = check(3, 4, star, [1]*3, True, {1, 2, 3}, stats)
    assert kept == [1]*3
    assert all(stats[k] for k in ("isolates", "degree-two ties", "flag decisions", "first port", "second port",
                                  "idle rounds", "disabled redirects", "repeated ports"))
    print("Small compression circuits", stats)


def wider():
    rng, stats = Random(19731), Counter()
    for b in (0, 1, 2, 3, 5, 9):
        v, m = 7*b+1, 6*b+1
        for trial in range(8):
            # Randomly orient a rooted forest and intersperse inactive records.
            records = []
            for x in range(1, min(m+1, v)):
                pair = (x, rng.randrange(x))
                records.append((rng.randrange(2), pair if rng.randrange(2) else pair[::-1]))
            records.extend((0, (0, 0)) for _ in range(m-len(records)))
            rng.shuffle(records)
            ranks = min(3, 2**v.bit_length())
            edges = [(*p, rng.randrange(ranks), rng.randrange(2)) for _, p in records]
            keep = [on for on, _ in records]
            terminals = {x for x in range(v) if rng.randrange(4) == 0}
            check(v.bit_length(), v, edges, keep, trial != 0, terminals, stats)
    print("Boundary compression circuits", stats)


if __name__ == "__main__":
    small()
    wider()
