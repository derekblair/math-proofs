"""Compare numerical interval-star queries with separately labelled generators."""

from collections import Counter
from itertools import permutations, product

from jump_modulator_replay import forest_diameter, optima


def expand(k, p, shift, items):
    beta = [sum(d for _, t, d in items if t <= i) for i in range(k)]
    pads = [max(0, p-1-(shift if i == 0 else 0)-b+(beta[i-1] if i else 0))
            for i, b in enumerate(beta)]
    amounts = pads + [max(0, d-1) for _, _, d in items]
    return [(s, t) for s, t, _ in items], [i for i, m in enumerate(amounts) for _ in range(m)]


def numbered(k, windows, owners):
    cutoff = k + len(windows)
    n = cutoff + len(owners)

    def arc(i, j):
        if i < k:
            return i+1 == j if j < k else j < cutoff and windows[j-k][0] == i
        if i < cutoff:
            s, t = windows[i-k]
            return j < k and s < j and t == j
        return j < cutoff and owners[i-cutoff] == j

    arcs = {(i, j) for i in range(n) for j in range(n) if arc(i, j)}
    order = set()
    for y in range(n):
        seen = {y}
        for _ in range(n):
            seen |= {i for i, j in arcs if j in seen}
        order.update((x, y) for x, i in arcs if i in seen)
    return arcs, order


def labelled(k, p, shift, items):
    """Use one record per label and subtract arrivals directly from each pad."""
    anchors = [('a', i) for i in range(k)]
    roots = [('r', i) for i in range(len(items))]
    arcs = set(zip(anchors, anchors[1:]))
    dummies, private = [], []
    for i, a in enumerate(anchors):
        incoming = sum(d for _, t, d in items if t == i)
        for j in range(p-1-incoming-(shift if i == 0 else 0)):
            dummies.append(('d', i, j))
            arcs.add((dummies[-1], a))
    for i, (s, t, d) in enumerate(items):
        arcs.add((anchors[s], roots[i]))
        if t < k:
            arcs.add((roots[i], anchors[t]))
        for j in range(d-1):
            private.append(('l', i, j))
            arcs.add((private[-1], roots[i]))
    # Put the private leaves before the dummy leaves in this independent order.
    labels = anchors + roots + private + dummies
    number = {x: j for j, x in enumerate(anchors + roots + dummies + private)}
    closure = arcs.copy()
    for v in labels:
        closure |= {(a, b) for a, i in closure if i == v for j, b in closure if j == v}
    return labels, number, arcs, closure


def widths(k, n, owners, edges, stats):
    """Check the ancestor chains and doubled interval bags on the actual lift."""
    cutoff = n-len(owners)
    home, chains, events = [], [], []
    for x in range(n):
        c = owners[x-cutoff] if x >= cutoff and k <= owners[x-cutoff] < cutoff else x
        base = c*(n+1)
        if x < k:
            chain = list(range(x+1))
            lo, hi = 0, n*(n+1)
        else:
            chain = list(range(k)) + [c] + ([] if x == c else [x])
            lo, hi = (base, base+n) if x == c else (base+x, base+x)
        assert lo <= hi
        for bit in (0, 1):
            home.append((lo, hi))
            chains.append([2*i+b for i in chain for b in (0, 1) if i != x or b <= bit])
            events.extend([(lo, -1), (hi, 1)])
    for v, chain in enumerate(chains):
        assert chain[-1] == v and len(chain) <= 2*k+4 and len(set(chain)) == len(chain)
        assert all(chains[u] == chain[:j+1] for j, u in enumerate(chain))
    for x, y in edges:
        assert x in chains[y] or y in chains[x]
        assert max(home[x][0], home[y][0]) <= min(home[x][1], home[y][1])
    active = peak = 0
    for _, delta in sorted(events):
        active -= delta
        peak = max(peak, active)
    assert active == 0 and peak <= 2*k+4
    stats["tight path and depth"] += peak == max(map(len, chains), default=0) == 2*k+4


def check(k, p, shift, items, stats):
    windows, owners = expand(k, p, shift, items)
    labels, number, generator, closure = labelled(k, p, shift, items)
    n = len(labels)
    cutoff = k + len(items)
    assert n == cutoff + len(owners)
    assert all(0 <= i < cutoff for i in owners)
    arcs, rel = numbered(k, windows, owners)
    assert {(number[x], number[y]) for x, y in generator} == arcs
    assert {(number[x], number[y]) for x, y in closure} == rel
    assert all(x != y for x, y in rel)
    threshold = shift+1+sum(d for _, _, d in items)
    if k and p >= threshold:
        assert n == k*p-shift+sum(d for _, t, d in items if t == k)
        stats["exact size"] += 1
        stats["padding boundary"] += p == threshold
    covers = {(x, y) for x, y in rel
              if not any((x, z) in rel and (z, y) in rel for z in range(n))}
    assert {(x, y) for x, y in covers if min(x, y) >= k} == {
        (cutoff+i, y) for i, y in enumerate(owners) if k <= y < cutoff}
    private = {(2*i, 2*i+1) for i in range(n)}
    lifted = private | {(2*x, 2*y+1) for x, y in covers}
    d = forest_diameter(2*n, lifted, range(2*k))
    assert d is not None and d <= 4
    widths(k, n, owners, lifted, stats)
    stats["queries"] += 1
    stats["diameter four"] += d == 4
    stats["redundant generator"] += arcs != covers
    stats["maximum vertices"] = max(stats["maximum vertices"], 2*n)
    if n <= 7:
        count = 0
        for positions in permutations(range(n)):
            value = dict(zip(labels, positions))
            count += all(value[x] <= value[y] for x, y in closure)
        mask = sum(1 << (2*n*x+y) for x, y in private)
        assert optima(2*n, lifted) == (max(0, n-1), count, mask)
        stats["literal counts"] += 1


def main():
    stats = Counter()
    for k in range(4):
        choices = [(s, t, d) for s in range(k) for t in range(s+1, k+1)
                   for d in (1, 2, 3)]
        for length in range(3):
            for items in product(choices, repeat=length):
                for p, shift in ((1, 0), (3, 1), (5, 2), (11, 2)):
                    check(k, p, shift, items, stats)
    # Total behaviour on an out-of-range owner and a backward root exit.
    assert numbered(2, [(1, 0)], [3, 20]) == ({(0, 1), (1, 2)}, {(0, 1), (1, 2), (0, 2)})
    assert all(stats[key] for key in ("diameter four", "redundant generator", "padding boundary"))
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
