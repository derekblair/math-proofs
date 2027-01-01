"""Localized endpoint rectangles. Run with python3 -B and assertions enabled.

Check the occurrence sets independently from literal walks. Evaluate restricted
injections on small inputs and run the collision tape on selected examples.
Large block examples test counts only.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_joint import literal
from check_local import visit
from check_overlay import emit
from check_pair import factor
from check_rank_scale import scale
from check_segments import Schedule
from check_shores import rank
from check_twins import augment, automatic, compare, inject


def traces(rows, vertices, count, stats):
    """Rows on the full vertex set. Detect VC dimension at most one."""
    family = {frozenset(rows[x]) for x in vertices}
    assert len(family) == count
    cols = range(len(rows))
    r = rank(family, cols)
    assert count <= 2**r
    low = all(len({(i in s, j in s) for s in family}) < 4
              for i, j in combinations(cols, 2))
    if low:
        assert count <= r+1
    stats.update(local_families=1, vc_le_one=low, vc_above_one=not low)


def panel(raw, mixed):
    """Change only the representative probes, leaving both incidence lists raw."""
    n = len(raw)
    if mixed:
        closed = automatic(augment(raw, [True]*n), Counter())[0]
        flags = [any(closed[x] == closed[y] for y in row) for x, row in enumerate(raw)]
    else:
        flags = [False]*n
    data = augment(raw, flags)
    return data[1], data[2], *automatic(data, Counter())


def tickets(raw, stats, small=True, mixed=True):
    n = len(raw)
    _, out, inc = augment(raw, [False]*n)
    rows, cols, left, right = panel(raw, mixed)
    symmetric = out == inc
    stats.update(marked=rows != out, symmetric=symmetric)
    if mixed and symmetric:
        old_left, old_right = panel(raw, False)[2:]
    groups, explicit = defaultdict(set), defaultdict(set)
    proposals = pairs = walks = d = 0
    for a, (xs, ys) in enumerate(zip(inc, out, strict=True)):
        ls, rs = {left[x] for x in xs}, {right[y] for y in ys}
        l, r = len(ls), len(rs)
        if mixed and symmetric:
            prior = len({old_left[x] for x in xs})
            assert prior == len({old_right[y] for y in ys}) and l == r <= prior
            stats.update(local_comparisons=1, strict=l < prior)
        d = max(d, l, r)
        walks += len(xs)*len(ys)
        pairs += l*r
        proposals += l*r+len(xs)*r+l*len(ys)
        for i, j in product(ls, rs):
            groups[i, j].add(a)
        for x, j in product(xs, rs):
            groups[left[x], j].add(x)
        for i, y in product(ls, ys):
            groups[i, right[y]].add(y)
        if small:
            traces(rows, xs, l, stats)
            traces(cols, ys, r, stats)
            for x, y in product(xs, ys):
                explicit[left[x], right[y]].update((x, a, y))
    if small:
        assert groups == explicit
    e, arcs = sum(map(len, raw)), sum(map(len, out))
    cells = sum(map(len, groups.values()))
    volume = cells+len(groups)
    assert len(groups) <= pairs <= min(walks, arcs*d)
    assert cells <= proposals <= 3*min(walks, arcs*d)
    assert volume <= 4*min(walks, arcs*d) <= 6*min(walks, e*d)
    assert volume <= (n+1)*len(set(left))*len(set(right))
    stats.update(hosts=1, empty=not groups, directed=out != inc, repeats=e > arcs,
                 proposals=proposals, cells=cells, jobs=len(groups), walks=walks,
                 savings=volume < walks, unequal=len(set(left)) != len(set(right)))
    return rows, cols, left, right, groups, d, volume, proposals


def masks(table, p):
    out, inc, left, right, groups = table[:5]
    for (i, j), support in sorted(groups.items()):
        src = {x for x in support if left[x] == i}
        dst = {y for y in support if right[y] == j}
        mid = {a for a in support if a in out[i] and j in out[a]}
        assert mid == support & out[i] & inc[j]
        assert support == src | dst | mid
        yield sorted(support), [src, dst]+[mid]*p


class LocalSchedule(Schedule):
    """Emit collisions only over the group's own support. Keep global input IDs."""
    def __init__(self, table, k, stats):
        n = len(table[0])
        self.base, self.scratch = k*n, 3*k+1
        self.segments = []
        for domain, active in masks(table, k-2):
            rows = [[(s*n+x,) if x in sites else 0 for x in domain]
                    for s, sites in enumerate(active)]
            code = list(emit(inject(rows), self.base))
            assert max(op[1] for op in code) <= self.base+3*k
            assert len(code) <= (len(domain)+1)*factor(k, 2)
            self.segments.append(code)
        self.instructions = sum(map(len, self.segments))
        self.frames = [None]*max(map(len, self.segments), default=0)
        self.width = ((n+1)*factor(k, 2)).bit_length()
        assert self.instructions <= table[6]*factor(k, 2)
        stats.update(compiled=1, emitted=self.instructions)


def profile(raw, table, weights, stats, compile_tape=False):
    n, k = len(raw), len(weights)
    assert k > 2
    total, pins = 0, Counter()
    for _, active in masks(table, k-2):
        for assignment in product(*active):
            if len(set(assignment)) < k:
                continue
            value = prod(row[x] for row, x in zip(weights, assignment, strict=True))
            total += value
            for pin in enumerate(assignment):
                pins[pin] += value
    expected, exact = literal(raw, range(n), weights)
    assert total == expected
    assert all(pins[s, x] == exact[s, x] for s, x in product(range(k), range(n)))
    stats.update(profiles=1, entries=n*k, negative=sum(v < 0 for v in pins.values()),
                 cancelling=total == 0 and any(pins.values()))
    if compile_tape:
        plan = LocalSchedule(table, k, stats)
        compare(plan, weights, (2, 17, 257), expected, exact, stats)


def signed(mixed):
    stats, rng = Counter(), Random(182860)
    for n in range(5):
        arcs = list(permutations(range(n), 2))
        for key in range(1 << len(arcs)):
            raw = [[] for _ in range(n)]
            for i, (x, y) in enumerate(arcs):
                if key >> i & 1:
                    raw[x].extend([y]*(1+i % 3))
            for row in raw:
                rng.shuffle(row)
            table = tickets(raw, stats, mixed=mixed)
            for k in (3, 4):
                rows = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(k)]
                profile(raw, table, rows, stats)
            stats['exhaustive'] += 1
    for n, p, trial in product(range(5, 9), range(1, 5), range(8)):
        raw = [[y for y in reversed(range(n)) if x != y and rng.randrange(4)
                for _ in range(rng.randrange(1, 4))] for x in range(n)]
        rows = [[rng.randrange(-3, 4) for _ in raw] for _ in range(p+2)]
        profile(raw, tickets(raw, stats, mixed=mixed), rows, stats)
    for raw in ([], [[], []], [[1, 2, 2, 3], [4], [4, 4], [4], []],
                [[y for y in range(7) if x//3 != y//3 and y < 6] for x in range(7)],
                [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2], [0, 1, 2, 2, 3]]):
        rows = [[(-1 if i == 1 else 1)*(x+1) for x in range(len(raw))] for i in range(5)]
        profile(raw, tickets(raw, stats, mixed=mixed), rows, stats, True)
    if mixed:
        assert stats['marked'] and stats['strict']
    assert stats['pushes'] == stats['pops'] == 3*stats['emitted']
    assert all(stats[key] for key in ('negative', 'cancelling', 'savings', 'vc_above_one',
                                      'directed', 'unequal', 'repeats'))
    return stats


def families():
    stats = Counter()
    for power in range(1, 33):
        r = 1 << power
        s = 8*r**3
        n = 4*r*s
        e = n//2*(s+4)
        jobs = 2*r+n//8
        localized = 2*n+jobs
        q = e*r+(n+1)*scale(r, 3)
        keyed = n//2*((2*r+1)**5+3**5)
        assert localized < n+2*e <= q <= r*q < keyed
        stats['block_counts'] += 1
        if power == 1:
            raw = [list(range((x//s ^ 1)*s, (x//s ^ 1)*s+s)) for x in range(n//2)]
            raw.extend(list(range(x ^ 4, (x ^ 4)+4)) for x in range(n//2, n, 4)
                       for _ in range(4))
            table = tickets(raw, stats, small=False)
            assert len(table[4]) == jobs and table[5:] == (1, localized, n+2*e)
            stats.update(block_order=n, block_volume=localized)

    # Every proper sibling rectangle of the complete graph has rank one.
    for n in range(3, 18):
        raw = [[y for y in range(n) if y != x] for x in range(n)]
        table = tickets(raw, stats, small=False, mixed=False)
        assert table[5] == n-1 and table[6] == n*n*(n+1)
        assert table[6] > n*(n*(n-1)+n+1)
        mixed = tickets(raw, stats, small=False)
        assert mixed[5:] == (1, n+1, n*(2*n-1))
        stats['complete'] += 1
    return stats


def staircase():
    """One block has four copies of each side at each of s/4 steps."""
    stats = Counter()
    for power in range(2, 8):
        s = 1 << power
        t = s//4
        raw = [[] for _ in range(2*s)]
        for i in range(t):
            for j in range(i, t):
                for x, y in product(range(8*i, 8*i+4), range(8*j+4, 8*j+8)):
                    raw[x].append(y)
                    raw[y].append(x)
        table = tickets(raw, stats, small=False)
        rows, cols, left, right = table[:4]
        assert rows == cols == list(map(set, raw))
        assert left == right and len(set(left)) == 2*t
        assert Counter(map(len, raw)) == {4*j: 8 for j in range(1, t+1)}
        assert all(4*len({left[y] for y in row}) == len(row) for row in raw)
        assert visit(raw, tuple(range(2*s)), power+1, 5, Counter())[3] == 1
        squares = sum(j*j for j in range(1, t+1))
        assert table[5] == t and table[7] == 72*squares
        assert sum(len(row)**2 for row in raw) == 128*squares
        stats['built_components'] += 1

    # Full family by arithmetic only. The original first half supplies a
    # lower bound for the root recurrence. All degrees are at least four.
    for power in range(3, 35):
        r = 1 << power
        s = 8*r**3
        n, t = 4*r*s, s//4
        linear = t*(t+1)//2
        squares = t*(t+1)*(2*t+1)//6
        e = n//2*s+r*32*linear
        assert e == n*(6*r**3+1)
        quota = e*r+(n+1)*scale(r, 3)
        u = v = (n+1)*(2*r+2*r*t)**2
        assert u == (n+1)*(2*r+n//8)**2
        w = n//2*s*s+r*128*squares
        issue = n//2*(2*s+1)+r*72*squares
        first = n//2*(2*r+1)**5
        assert r*quota <= 7*n*r**5 < n*r**6 == n*s*s//64 <= r*72*squares
        assert first >= 16*n*r**5 and w >= n*s*s//2
        upper = first+n//2*3**14
        assert 2*upper <= 389*n*r**5 and upper < min(w, u, v)
        if r >= 256:
            assert upper < issue
        assert min(issue, u, v, w, first) > r*quota
        stats['arithmetic'] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('open profiles', dict(signed(False)))
    print('mixed profiles', dict(signed(True)))
    print('localized block and complete counts', dict(families()))
    print('staircase counts', dict(staircase()))
