"""Finite tests of a shared program built from directed sibling factors.

Run with python3 -B and assertions. Modular pivots supply factors afresh in
each field. Gate counts exclude factor discovery, interning and allocation.
Literal injections give the signed reference.
"""
from collections import Counter
from itertools import product
from math import factorial, perm
from random import Random

from check_stored_dag import sweep
from check_stored_jet import hosts, literal


def factor(adj, s, t, q, counts):
    """Each outer product removes a residual row and column."""
    a = {(x, y): int(y in adj[x]) for x in s for y in t}
    basis = []
    while any(a.values()):
        i, j = next(k for k, value in a.items() if value)
        u = {x: a[x, j] for x in s}
        v = {y: a[i, y]*pow(a[i, j], -1, q) % q for y in t}
        a = {(x, y): (value-u[x]*v[y]) % q for (x, y), value in a.items()}
        assert not any(a[x, j] for x in s) and not any(a[i, y] for y in t)
        basis.append((u, v))
    assert len(basis) <= min(len(s), len(t))
    for x in s:
        for y in t:
            assert sum(u[x]*v[y] for u, v in basis) % q == int(y in adj[x])
    counts.update(cuts=1, empty_cut=not basis, columns=len(basis),
                  nonbinary=sum(val > 1 for pair in basis for vec in pair for val in vec.values()))
    return basis


def decompose(adj, order, q, counts):
    bases = {}

    def visit(vs):
        if len(vs) < 2:
            return
        mid = len(vs)//2
        l, r = vs[:mid], vs[mid:]
        for s, t in ((l, r), (r, l)):
            bases[s, t] = factor(adj, s, t, q, counts)
        visit(l)
        visit(r)

    visit(order)
    return bases


class Dag:
    """Intern ordered expressions and emit just the reachable gates."""
    def __init__(self, n, p):
        self.rows = [tuple(range(i*n, (i+1)*n)) for i in range(p+2)]
        self.base = (p+2)*n
        self.index = {}
        self.ops = []
        self.requests = 0
        self.one = self.gate("const", 1)

    def gate(self, op, a, b=None):
        key = op, a, b
        self.requests += 1
        if key not in self.index:
            self.index[key] = self.base+len(self.ops)
            self.ops.append(key)
        return self.index[key]

    def coeff(self, z):
        if z in (-1, 0, 1):
            return self.gate("const", z)
        half = self.coeff(z//2)
        y = self.gate("add", half, half)
        return self.gate("add", y, self.one) if z % 2 else y

    def total(self, terms):
        z = self.coeff(0)
        for x in terms:
            z = self.gate("add", z, x)
        return z

    def code(self, root):
        live = {root}
        for j in reversed(range(len(self.ops))):
            op, a, b = self.ops[j]
            if self.base+j in live and op != "const":
                live.update((a, b))
        code = []
        address = list(range(self.base))
        for j, (op, a, b) in enumerate(self.ops, self.base):
            if j not in live:
                address.append(None)
                continue
            if op != "const":
                a, b = address[a], address[b]
                assert a is not None and b is not None
            address.append(self.base+1+len(code))
            code.append((op, address[j], a, b))
        code.extend([("const", self.base, 1, None),
                     ("mul", self.base, self.base, address[root])])
        assert len(code) <= len(self.index)+2 <= self.requests+2
        return code


def compile_cut(adj, order, bases, q, p, counts, *, hybrid=False):
    n, e, d = len(adj), sum(map(len, adj)), (max(1, len(adj))-1).bit_length()
    r = max([1]+list(map(len, bases.values())))
    tape = Dag(n, p)
    source, target = tape.rows[:2]
    probes = []

    def extend(s, t, weights, inherited):
        """Old terms restrict to s×t. The new right factor works on both shores."""
        here, carry = list(inherited), list(inherited)
        for left, right in bases[s, t]:
            u = {x: tape.coeff(left[x]) for x in s}
            v = {y: tape.coeff(right[y]) for y in t}
            a = {x: tape.total(tape.gate("mul", weights[z], u[z]) for z in s if z in adj[x])
                 for x in s}
            b = {y: tape.total(tape.gate("mul", weights[z], v[z]) for z in t if y in adj[z])
                 for y in s+t}
            here.extend(((a, v), (u, b)))
            carry.append((u, b))
        if p == 1:
            probes.append((s, t, here, len(inherited)))
        return here, carry

    def moment(side, vertices, row, terms):
        def point(x):
            h = row[x]
            for pair in terms:
                h = tape.gate("mul", h, pair[side][x])
            return h
        return tape.total(point(x) for x in vertices)

    def direct(s, t, factors):
        def pair(x, y):
            h = tape.gate("mul", source[x], target[y])
            for strip in factors:
                dot = tape.total(tape.gate("mul", a[x], b[y]) for a, b in strip)
                h = tape.gate("mul", h, dot)
            return h
        return tape.total(tape.total(pair(x, y) for y in t) for x in s)

    def visit(vs, paths, old, depth, carry=0):
        if len(vs) < 2:
            return tape.coeff(0)
        mid = len(vs)//2
        l, rgt = vs[:mid], vs[mid:]
        parts = []
        for s, t in ((l, rgt), (rgt, l)):
            factors, child = [], []
            for z, earlier in zip(paths, old, strict=True):
                block, inherited = extend(s, t, z, earlier)
                assert len(inherited) <= (depth+1)*r
                assert len(block) <= (depth+2)*r <= (d+1)*r
                factors.append(block)
                child.append(inherited)
            rank = len(bases[s, t])
            span = carry+2*rank+1
            if hybrid and span**p > (len(vs)+1)*span:
                parts.append(direct(s, t, factors))
                counts["direct"] += 1
            else:
                parts.append(tape.total(tape.gate("mul", moment(0, s, source, terms),
                                                   moment(1, t, target, terms))
                                        for terms in product(*factors)))
                counts["expanded"] += 1
            parts.append(visit(s, paths, child, depth+1, carry+rank))
        return tape.total(parts)

    leaves = 0

    def eliminate(rows, paths):
        nonlocal leaves
        if not rows:
            leaves += 1
            return visit(order, paths, [[] for _ in paths], 0)
        head, *tail = rows
        free = eliminate(tail, paths+[head])
        collisions = []
        for i, row in enumerate(tail):
            merged = tuple(tape.gate("mul", a, b) for a, b in zip(head, row, strict=True))
            collisions.append(eliminate(tail[:i]+[merged]+tail[i+1:], paths))
        return tape.gate("add", free, tape.gate("mul", tape.coeff(-1), tape.total(collisions)))

    root = eliminate(tape.rows[2:], [])
    assert leaves == factorial(p)
    code = tape.code(root)
    # The earlier pair compiler needed a distinct such key for every pair.
    if not hybrid:
        assert not any(op == "mul" and a < n and n <= b < 2*n for op, a, b in tape.ops)
    # Bound requests before interning. Per level, the two directions have
    # at most 2nr factor coordinates with ≤ 2b requests each. Internal arcs
    # enter at most two sums per channel and role. There are seven seeds or
    # additions per split, plus the two moment contractions. The collision
    # tree has p! - 1 merges and under 2p! internal nodes.
    b, width = (q-1).bit_length(), (d+1)*r
    rate = 2*(p+3)*n*width**p+7*n+p*r*((4*b+3)*n+4*e)
    limit = 2+leaves*(2*n+10+d*rate)
    if not hybrid:
        assert len(code) <= tape.requests+2 <= limit
    counts.update(programs=1, leaves=leaves, requests=tape.requests,
                  reused=tape.requests-len(tape.ops), instructions=len(code))
    if p == 1:
        check_paths(adj, q, tape, probes, counts)
    return code


def check_paths(adj, q, tape, probes, counts):
    """Before pruning, check each ordered pair on each single middle basis input."""
    n = len(adj)
    for z in range(n):
        v = [0]*(3*n)
        v[2*n+z] = 1
        for op, a, b in tape.ops:
            v.append((a if op == "const" else v[a]+v[b] if op == "add" else v[a]*v[b]) % q)
        for s, t, terms, old in probes:
            outside = z not in s+t
            for x in s:
                for y in t:
                    value = int(z in adj[x] and y in adj[z])
                    parts = [v[a[x]]*v[b[y]] for a, b in terms]
                    assert sum(parts[:old]) % q == value*outside
                    assert sum(parts) % q == value
                    counts.update(entries=1, external=value*outside, multiple=outside and old > 1)


def verify(raw, p, rows, programs, counts):
    total, pins = literal(raw, rows, counts)
    inputs = sum(rows, [])
    radius = (2*len(raw))**(p+2)
    values, modulus = [0]*len(inputs), 1
    for q, code in programs:
        out, residues = sweep(code, inputs, q, counts)
        assert out == total % q and residues == [pin % q for pin in pins]
        inv = pow(modulus, -1, q)
        values = [a+modulus*((b-a)*inv % q) for a, b in zip(values, residues, strict=True)]
        modulus *= q
    assert modulus > 2*radius
    assert [v if v <= radius else v-modulus for v in values] == pins
    counts.update(profiles=1)


def growth(m, mixed=False):
    """The bipartite support has rank at most two on every rectangle."""
    p, q = 3, 257
    n = p+m
    adj = [set(range(p, n)) for _ in range(p)]+[set(range(p)) for _ in range(m)]
    order = tuple(range(1, n))+(0,) if mixed else tuple(range(n))
    counts = Counter()
    bases = decompose(adj, order, q, counts)
    r = max(map(len, bases.values()))
    assert r == (2 if mixed else 1)
    code = compile_cut(adj, order, bases, q, p, counts)
    y, pins = sweep(code, [1]*((p+2)*n), q, counts)
    ends = [(t-1)*perm(s, p) for t, s in ((p, m), (m, p)) for _ in range(t)]
    mids = [s*(s-1)*perm(t-1, p-1) for t, s in ((p, m), (m, p)) for _ in range(t)]
    assert sum(ends) == sum(mids)
    assert y == sum(ends) % q and pins == [v % q for v in ends*2+mids*p]
    if m == 640:
        assert len(code) < m*(m-1)
    print("Bipartite (m, rank, pair floor, instructions):", (m, r, m*(m-1), len(code)))


def cases(rng):
    # The top left-to-right block has determinant two.
    yield [[4, 5], [3, 5], [3, 4], [1, 2], [0, 2], [0, 1]], tuple(range(6))
    seen = Counter()
    for raw in hosts(rng):
        n = len(raw)
        seen[n] += 1
        if n <= 3 or seen[n] <= 4:
            yield raw, tuple(rng.sample(range(n), n))


def main():
    rng, counts = Random(93182), Counter()
    qs = (2, 257, 65537)
    for raw, order in cases(rng):
        n = len(raw)
        for row in raw:
            row.extend(rng.choices(row, k=len(row)))
            rng.shuffle(row)
        adj = list(map(set, raw))
        factors = {q: decompose(adj, order, q, counts) for q in qs}
        ranks = {tuple(map(len, bases.values())) for bases in factors.values()}
        counts.update(hosts=1, duplicate=any(len(a) < len(b) for a, b in zip(adj, raw, strict=True)),
                      changed=len(ranks) > 1)
        full = n == 6 and all(len(row) == n-1 for row in adj)
        for p in range(5 if full or n < 2 else 4):
            programs = [(q, compile_cut(adj, order, bases, q, p, counts))
                        for q, bases in factors.items()]
            signed = [[rng.randrange(-2, 3) for _ in order] for _ in range(p+2)]
            alternating = [[1]*n, [(-1)**x for x in range(n)]]+[[1]*n]*p
            for rows in (signed, alternating):
                verify(raw, p, rows, programs, counts)
    assert all(counts[k] for k in ("duplicate", "negative", "cancelled", "zero_weights",
                                   "changed", "nonbinary", "external", "multiple", "reused"))
    print("Sibling programs:", dict(counts))
    growth(28, mixed=True)
    for m in (28, 54, 80, 160, 320, 640):
        growth(m)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
