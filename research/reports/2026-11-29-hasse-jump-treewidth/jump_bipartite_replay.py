"""Height-two adaptation of Balabán (arXiv:2612.33509), finite checks.

Generate the strict matrix by edge rules, independently interpret
unions, joins and recolourings, then compare every row. Two copies
include the entire inter-copy interface. A copy always finishes in
base colours. No optimality oracle at width 151 is assumed.
"""

from collections import defaultdict
from itertools import combinations, islice, permutations, product

AX, AY = "AX", "AY"
P = ("P0", "P1")
D = ("DL", "DR")
C = [[f"C{p}.{j}" for j in range(10)] for p in range(2)]
B = {(t, s): [f"{t}{s}.{j}" for j in range(14)] for t in "XTYZ" for s in range(2)}
ROLES = [[AX, AY, P[0], D[0]], [P[1], D[1], *C[0], *C[1]]]
for (_, side), names in B.items():
    ROLES[side].extend(names)
SIDE = {r: s for s, names in enumerate(ROLES) for r in names}
TESTS = [(r,) for r in SIDE if r not in D] + list(islice(combinations(B["X", 0], 2), 20))
BASE, K = len(SIDE), 151
assert BASE == 138 and len(set(TESTS)) == 156 > K and 24*K+1 == 3625


def masks(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low


class Matrix:
    def __init__(self):
        self.role, self.request, self.rows = [], [], []
        self.shores = [0, 0]
        self.old = defaultdict(int)

    def add(self, r, want=()):
        v = len(self.role)
        self.role.append(r)
        self.request.append(tuple(want))
        self.rows.append(0)
        self.shores[SIDE[r]] |= 1 << v
        for a in want:
            assert SIDE[a] != SIDE[r]
            self.edge(v, self.old[a])
        return v

    def finish(self, vertices):
        for v in vertices:
            self.old[self.role[v]] |= 1 << v

    def edge(self, v, vertices):
        self.rows[v] |= vertices
        for u in masks(vertices):
            self.rows[u] |= 1 << v

    def pair(self, v, u):
        self.edge(v, 1 << u)

    def group(self, kind, side, role, want):
        g = {"u": self.add(role, want)}
        assert SIDE[role] == side
        for s in (0, 1):
            for r in B[kind, s]:
                g[r] = self.add(r)
        return g

    def layer(self, items, b):
        n = sum(items)
        xs, ys, zs = {}, {}, {}
        start = len(self.rows)
        chain = []
        for i in range(n+1):
            p = i % 2
            if i:
                ys[i] = self.group("Y", 0, AY, B["X", 1]+B["T", 1]+C[0]+C[1])
                chain.append(ys[i])
            g = self.group("T" if i == n else "X", 0, AX, B["Y", 1]+([] if i else B["Z", 1]))
            xs[i] = g
            chain.append(g)
            for j in range(5):
                g["w", j] = self.add(C[1-p][j], [AY])
                if i:
                    g["x", j] = self.add(C[p][j], [AY])
                    g["y", j] = self.add(C[p][j])
            if i and i % b == 0:
                g["marker"] = self.add(C[0][5], [AY])

        for h, a in enumerate(items):
            for l in range(1, a+1):
                p = l % 2
                g = self.group("Z", p, P[p], B["T", 1-p])
                zs[h, l] = g
                if l > 1:
                    self.pair(g["u"], zs[h, l-1]["u"])
                for j in range(10):
                    g["z", j] = self.add(C[p][j], [AY])

        # Every guard sees all opposite-shore members of its own group.
        for g in chain + list(zs.values()):
            for r, v in g.items():
                if r in SIDE:
                    for u in g.values():
                        if SIDE[self.role[u]] != SIDE[r]:
                            self.pair(v, u)
        for i, g in enumerate(chain):
            for h in chain[:i]:
                for r in self.request[g["u"]]:
                    if r in h:
                        self.pair(g["u"], h[r])
        for i, yi in ys.items():
            for j, g in xs.items():
                for kind, condition in (("w", j != i-1), ("x", j and j != i), ("y", 0 < j <= i)):
                    if condition:
                        for a in range(5):
                            self.pair(yi["u"], g[kind, a])
                if "marker" in g:
                    self.pair(yi["u"], g["marker"])
            for g in zs.values():
                for j in range(10):
                    self.pair(yi["u"], g["z", j])
        self.finish(range(start, len(self.rows)))
        return xs, ys, zs

    def copy(self, items, b):
        first = len(self.rows)
        anchors = [self.add(r) for r in SIDE]
        self.finish(anchors)
        groups = self.layer(items, b)
        tests = []
        for f in TESTS + [tuple(rs) for rs in ROLES]:
            t = self.add(D[1-SIDE[f[0]]], f)
            tests.append(t)
            self.finish([t])
        assert len(self.rows)-first == 112*sum(items)+len(items)//3+330
        return anchors, groups, tests


class Expression:
    """Stream batches with distinct input colours. Store left-to-right arcs."""

    def __init__(self, m):
        self.m = m
        self.rows = [0]*len(m.rows)
        self.bits = defaultdict(int)
        self.role = {}
        self.seen = 0
        self.peak = 0
        self.links = 0

    def batch(self, vertices, temporary):
        assert set(temporary) <= set(vertices)
        colour = {v: temporary.get(v, self.m.role[v]) for v in vertices}
        assert len(set(colour.values())) == len(vertices)
        # Build the induced graph on this batch in isolation, with one
        # oriented join per edge, then take the disjoint union.
        subset = sum(1 << v for v in vertices)
        assert not self.seen & subset
        self.seen |= subset
        for v, a in colour.items():
            if SIDE[self.m.role[v]] == 0:
                self.rows[v] = self.m.rows[v] & subset
                self.links += self.rows[v].bit_count()
            if self.bits[a]:
                assert self.role[a] == self.m.role[v]
            self.role[a] = self.m.role[v]
            self.bits[a] |= 1 << v
        self.peak = max(self.peak, sum(bool(b) for b in self.bits.values()))

    def join(self, a, b):
        assert a != b and self.bits[a] and self.bits[b]
        if SIDE[self.role[a]]:
            a, b = b, a
        assert (SIDE[self.role[a]], SIDE[self.role[b]]) == (0, 1)
        for v in masks(self.bits[a]):
            self.rows[v] |= self.bits[b]
        self.links += 1

    def release(self, a):
        assert self.bits[a] and a not in SIDE
        r = self.role[a]
        assert self.role[r] == r
        self.bits[r] |= self.bits[a]
        self.bits[a] = 0

    def connect(self, a, v):
        for r in self.m.request[v]:
            self.join(a, r)

    def copy(self, items, order, parts, extra):
        anchor, (xs, ys, zs), tests = parts
        self.batch(anchor, {})
        self.x(xs[0], 0, False, extra)
        i = 0
        for h in order:
            for l in range(1, items[h]+1):
                i += 1
                p = i % 2
                assert p == l % 2
                y, z = ys[i], zs[h, l]
                tmp = {y["u"]: "gamma", z["u"]: p}
                for j in range(10):
                    tmp[z["z", j]] = (p if j < 5 else 1-p, j % 5)
                self.batch([*y.values(), *z.values()], tmp)
                self.connect("gamma", y["u"])
                self.connect(p, z["u"])
                if l > 1:
                    self.join(1-p, p)
                    self.release(1-p)
                if l == items[h]:
                    self.release(p)
                for j in range(5):
                    self.join((p, j), AY)
                    self.join((1-p, j), AY)
                    self.release((1-p, j))
                self.x(xs[i], i, i == sum(items), extra)
        for t in tests:
            self.batch([t], {t: "gamma"})
            self.connect("gamma", t)
            self.release("gamma")
        assert all(a in SIDE for a, bits in self.bits.items() if bits)

    def x(self, g, i, final, extra):
        p = i % 2
        tmp = {g["u"]: 1-p}
        marker = "epsilon" if extra else p
        for j in range(5):
            tmp[g["w", j]] = (1-p, j)
            if i:
                tmp[g["x", j]] = (p, j)
        if "marker" in g:
            tmp[g["marker"]] = marker
        self.batch(list(g.values()), tmp)
        self.connect(1-p, g["u"])
        self.release(1-p)
        if i:
            for j in range(5):
                self.join((p, j), AY)
                self.join("gamma", C[p][j])
                self.release((p, j))
            self.release("gamma")
        for j in range(5):
            self.join((1-p, j), AY)
            if final:
                self.release((1-p, j))
        if "marker" in g:
            self.join(marker, AY)
            self.release(marker)

    def verify(self):
        left, right = self.m.shores
        assert self.seen == left | right == (1 << len(self.rows))-1
        assert all(self.bits[r] == self.m.old[r] for r in SIDE)
        symmetric = self.rows.copy()
        for v in masks(left):
            assert self.rows[v] & left == 0
            for u in masks(self.rows[v]):
                symmetric[u] |= 1 << v
        assert all(not self.rows[v] for v in masks(right))
        assert symmetric == self.m.rows


def valid(items, order, b):
    return all(sum(items[h] for h in order[i:i+3]) == b for i in range(0, len(items), 3))


def check(items, b, yes):
    assert all(b < 4*a and 2*a < b and a % 2 == 0 for a in items)
    assert 3*sum(items) == b*len(items)
    orders = list(permutations(range(len(items))))
    good = [o for o in orders if valid(items, o, b)]
    assert bool(good) == yes
    m = Matrix()
    copies = [m.copy(items, b) for _ in range(2)]
    old, new = copies[0][0], copies[1][2]
    assert len({m.rows[v] & sum(1 << t for t in new) for v in old}) == BASE
    assert len({m.rows[t] & sum(1 << v for v in old) for t in new}) == len(new)
    e = Expression(m)
    for c in copies:
        e.copy(items, good[0] if yes else orders[0], c, not yes)
    e.verify()
    assert e.peak == (151 if yes else 152)
    print("items", items, "orders", len(good), "vertices", len(m.rows),
          "edges", sum(row.bit_count() for row in e.rows), "joins", e.links, "peak", e.peak)


def recovery():
    # Enumerate arbitrary placements, allowing interleaving and reversal.
    # Compare the no-crossing test with constancy of the bin on each path.
    total = passes = 0
    for items in ((2, 2, 2), (2, 2, 4), (2, 6), (4, 4)):
        n = sum(items)
        for b in (2, 3, 4, 6):
            if n % b:
                continue
            for positions in permutations(range(n)):
                total += 1
                at = 0
                bins = [0]*(n//b)
                stuck = clean = True
                for size in items:
                    path = positions[at:at+size]
                    at += size
                    bins[path[0]//b] += size
                    stuck &= len({i//b for i in path}) == 1
                    clean &= all(not (min(i, j) < cut <= max(i, j))
                                 for i, j in zip(path, path[1:]) for cut in range(b, n, b))
                assert clean == stuck
                if clean:
                    assert bins == [b]*len(bins)
                    passes += 1
    print("placements", total, "respecting boundaries", passes)

    # Independent arithmetic controls for the colour pressure at X_i.
    controls = 0
    for base in product((0, 1), repeat=5):
        for marker in (0, 1):
            if 12 + marker + sum(base) <= 13:
                assert 10 + 5 - sum(base) > 13
                controls += 1
    print("feasible marker/base patterns", controls)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check((2, 2, 2), 6, True)
    check((8, 8, 10, 10, 12, 12), 30, True)
    check((8, 8, 8, 12, 12, 12), 30, False)
    recovery()
