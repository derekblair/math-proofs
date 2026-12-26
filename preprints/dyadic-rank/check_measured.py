"""Independent integer checks for the measured schoolbook traversal.

Reuses the selection checker for the signed boards. Dense suffix products
provide an independent implementation of the strip updates. Only Python
standard library modules are needed. This does not elaborate Lean.
"""

from collections import Counter
from itertools import permutations, product
from math import factorial, prod
from random import Random

from check_archive import bank, c, check, recover, search


def halves(ids):
    return ids[:len(ids)//2], ids[len(ids)//2:]


def split_keys(ids):
    x, y = halves(ids)
    return (x, y), (y, x)


def decode(graph, archive, q, b, alpha, rank, stats):
    n = len(graph)
    d, m = c(n), sum(map(len, graph))
    count = 2*(2**d-1)
    setup = (d+1)*((n+m)*(4*d+2)+n*(2*d+1)) + count
    traffic = 1 + 3*c(n+setup+1)
    binary = (2*d+1)*traffic + b+alpha+1
    mul = 4*(b+1)*b

    def fees(s):
        k = (c(s+1)+d)*(s+1)+2
        reduction = 4*(b+1)*k + k+alpha+1
        return k, reduction + 2*b*mul, reduction + mul + b+alpha+1

    def read(value, width):
        bias = 1 << (width-1)
        code = (value + bias) % (2*bias)
        assert code-bias == value
        return (code-bias) % q

    cost = n*binary + count*traffic
    strips = {}
    for src, dst, D, (basis, rows) in archive:
        s = len(basis)
        k, reciprocal, left = fees(s)
        inv = pow(read(D, k), q-2, q)
        assert inv*D % q == 1
        cost += reciprocal
        cols = []
        for j, mask in enumerate(basis):
            cost += d+alpha+1
            a, z = {}, {}
            for i, row in zip(src, rows, strict=True):
                a[i] = read(row[j], k)*inv % q
                cost += left
                stats['negative_words'] += row[j] < 0
            for i in dst:
                z[i] = (mask >> i) & 1
                cost += binary
            cols.append((a, z))
        for i, j in product(src, dst):
            assert sum(f[i]*g[j] for f, g in cols) % q == (j in graph[i])
        strips[tuple(src), tuple(dst)] = cols
    _, fixed, left = fees(rank)
    budget = n*binary + d*n*(d+alpha+1 + rank*(left+binary)) + count*(fixed+traffic)
    assert cost <= budget
    stats['openings'] += 1
    stats['binary_primes'] += q == 2
    return strips


def extend(A, B, a, z, weight, order, q):
    """Build A diag(weight) B. Restrict ancestor corrections to both children."""
    result = {}

    def visit(ids, depth, outside):
        if not depth:
            size = len(ids)
            return 2*size**2, 2*size**2, 2*size**3+size**2
        size = len(ids)
        av = bv = size
        work = 0
        for (x, y), rev in zip(split_keys(ids), reversed(split_keys(ids))):
            # The sibling y contributes a low-rank correction inside x.
            correction = [(f, {j: sum(g[t]*weight[t]*B[t][j] for t in y) % q for j in x})
                          for f, g in a[x, y]]
            ax, bx, lower = visit(x, depth-1, outside + correction)
            s, u = len(a[x, y]), len(z[rev])
            av += ax + 2*size*s
            bv += bx + 2*size*u
            work += lower + len(a[rev])*bx + len(z[x, y])*ax + len(x)*len(a[rev])
            work += 2*size*u*s + 2*len(x)*s
            cols = outside + [(f, {j: sum(g[t]*weight[t]*B[t][j] for t in y) % q for j in y})
                              for f, g in a[x, y]]
            cols += [({i: sum(A[i][t]*weight[t]*f[t] for t in x) % q for i in x}, g)
                     for f, g in z[x, y]]
            result[x, y] = cols
        return av, bv, work

    _, _, ops = visit(order, c(len(order)), [])
    C = [[sum(A[i][t]*weight[t]*B[t][j] for t in order) % q for j in range(len(order))]
         for i in range(len(order))]
    for (x, y), cols in result.items():
        for i, j in product(x, y):
            assert sum(f[i]*g[j] for f, g in cols) % q == C[i][j]
    return C, result, ops


class Arithmetic:
    """Count a fold of k operands as max(0,k-1) ring operations."""

    def __init__(self, q):
        self.q, self.ops = q, 0

    def fold(self, op, values):
        xs = list(values)
        self.ops += max(0, len(xs)-1)
        return op(xs) % self.q

    def dot(self, a, b):
        return self.fold(sum, (self.fold(prod, pair) for pair in zip(a, b, strict=True)))

    def block(self, x, y, strips, u, v):
        if len(x)+len(y) <= 1:
            return 0
        if not strips:
            return self.fold(prod, (self.fold(sum, (u[i] for i in x)),
                                    self.fold(sum, (v[i] for i in y))))
        if len(strips) == 1:
            return self.fold(sum, (
                self.fold(prod, (self.dot((u[i] for i in x), (f[i] for i in x)),
                                 self.dot((v[i] for i in y), (g[i] for i in y))))
                for f, g in strips[0]))

        def moments(side, ids, weights):
            first, second = halves(strips)
            a = [[self.fold(prod, [weights[i]]+[pair[side][i] for pair in index])
                  for i in ids] for index in product(*first)]
            b = [[self.fold(prod, (pair[side][i] for pair in index))
                  for i in ids] for index in product(*second)]
            return [[self.dot(f, g) for g in b] for f in a]

        return self.fold(sum, (self.dot(a, b) for a, b in
                               zip(moments(0, x, u), moments(1, y, v), strict=True)))


def envelope(n, r, k, m, j):
    d = c(n)
    R = r*(1+d*k)
    vector = 2+d*(4*R+1)
    path = 1+d*r+2+d*(2*R*vector+4*R*R+2*R)
    return m*n*path+n*(j+3+d*(2*(10*j+20)*R**j+3))


def contract(order, A, a, u, v, paths, diag, q, r, stats):
    n, d = len(order), c(len(order))
    field = Arithmetic(q)
    kernels = []
    for ws in paths:
        B, z = A, a
        for weight in reversed(ws):
            B, z, ops = extend(A, B, a, z, weight, order, q)
            field.ops += ops
        assert all(len(block) <= r*(1+d*len(ws)) for block in z.values())
        kernels.append((B, z))

    def visit(ids, depth):
        if not ids:
            return 0
        if not depth:
            i, = ids
            if not diag:
                return 0
            return field.fold(prod, (u[i], v[i], field.fold(prod, (B[i][i] for B, _ in kernels))))
        children = [visit(x, depth-1) for x in halves(ids)]
        cross = [field.block(x, y, [z[x, y] for _, z in kernels], u, v) for x, y in split_keys(ids)]
        return field.fold(sum, children+cross)

    answer = visit(order, d)
    direct = sum(u[i]*v[j]*prod(B[i][j] for B, _ in kernels)
                 for i, j in product(order, repeat=2) if diag or i != j)
    assert answer == direct % q
    m = sum(map(len, paths))
    assert field.ops <= envelope(n, r, max(map(len, paths), default=0), m, len(paths))
    stats['traversals'] += 1
    return answer, field.ops


def leaf_sum(p, fee):
    if not p:
        return fee(0)
    return leaf_sum(p-1, lambda j: fee(j+1)) + (p-1)*leaf_sum(p-1, fee)


def cycle_count(perm):
    seen, cycles = set(), 0
    for i in perm:
        if i not in seen:
            cycles += 1
            while i not in seen:
                seen.add(i)
                i = perm[i]
    return cycles


def sieve(rows, leaf, q, b, n):
    if not rows:
        return (*leaf([]), 0)
    first, *tail = rows
    value, cols, transfers = sieve(tail, lambda zs: leaf([first]+zs), q, b, n)
    mul, add = 4*(b+1)*b, 2*(b+1)
    for i in range(len(tail)):
        merged = [[val*(first[x] if i == j else 1) % q for x, val in enumerate(row)]
                  for j, row in enumerate(tail)]
        sub, fee, child = sieve(merged, leaf, q, b, n)
        moves = sum(2+(i == j) for j in range(len(tail)) for _ in range(n))
        assert moves == (2*len(tail)+1)*n
        transfers += moves + child + 3
        value -= sub
        cols += fee + len(tail)*n*mul + add
    return value % q, cols + mul + add, transfers + 3


def check_case(graph, order, paths, diag, inject, M, u, v, alpha, stats, copies=False):
    n, d = len(order), c(len(order))
    m = sum(map(len, paths))
    A = [[int(j in row) for j in range(n)] for row in graph]
    archive = []
    check(graph, list(order), alpha, archive)
    rank = max([1]+[len(payload[0]) for _, _, _, payload in archive])
    D = prod(x[2] for x in archive)
    stats['excluded_two'] += D % 2 == 0
    B = (n*M)**(2+m)
    qs = [q for q in bank(n) if D % q][:c(2*B+1)]
    assert len(qs) == c(2*B+1)
    b = c(search(2+(d+c(M))*(2+m)+d*2*d*n))
    residues = []
    for q in qs:
        assert q <= 2**b
        a = decode(graph, archive, q, b, alpha, rank, stats)
        if inject:
            def leaf(zs):
                val, ops = contract(order, A, a, u, v, [[z] for z in zs], False, q, rank, stats)
                return val, ops*2*(b+1)*(2*b+1)

            value, price, transfers = sieve([ws[0] for ws in paths], leaf, q, b, n)
            overhead = proxy = 0
            for i in range(m):
                proxy = (i+1)*proxy + i*i*n + i+1
                overhead = (i+1)*overhead + i*i*n*4*(b+1)*b + (i+1)*2*(b+1) + 4*(b+1)*b
            assert transfers <= 3*proxy
            stats['sieve_transfers'] += transfers
            limit = leaf_sum(m, lambda j: envelope(n, rank, 1, j, j))
            assert limit <= factorial(m)*envelope(n, rank, 1, m, m)
            assert price <= overhead + limit*2*(b+1)*(2*b+1)
        else:
            value, ops = contract(order, A, a, u, v, paths, diag, q, rank, stats)
            assert ops <= envelope(n, rank, m, m, len(paths))
        residues.append(value)

    # Reference calculation over integer assignments, with no modular arithmetic.
    if inject:
        expected = sum(u[x]*v[y]*prod(ws[0][i]*A[x][i]*A[i][y]
                                      for ws, i in zip(paths, zs, strict=True))
                       for x, y, *zs in permutations(order, 2+m))
    else:
        def walk(x, y, ws):
            return sum(prod(w[i] for w, i in zip(ws, mid, strict=True))
                       * prod(A[i][j] for i, j in zip((x,)+mid, mid+(y,), strict=True))
                       for mid in product(order, repeat=len(ws)))
        expected = sum(u[x]*v[y]*prod(walk(x, y, ws) for ws in paths)
                       for x, y in product(order, repeat=2) if diag or x != y)
    result = recover(B, qs, residues)
    assert result == expected
    if copies:
        assert inject and m >= 3 and all(A[x][y] == A[y][x] for x, y in product(order, repeat=2))
        images = {frozenset(tuple(sorted((a, i))) for a in (x, y) for i in zs)
                  for x, y, *zs in permutations(order, 2+m)
                  if all(A[x][i] and A[i][y] for i in zs)}
        assert divmod(abs(result), 2*factorial(m)) == (len(images), 0)
        stats['edge_sets'] += len(images)
        stats['normalized'] += 1
    stats['injections' if inject else 'paths'] += 1
    stats['negative'] += expected < 0
    stats['empty_streams'] += not qs


def main():
    rng, stats = Random(18238), Counter()
    for p in range(9):
        hist = Counter(map(cycle_count, permutations(range(p))))
        assert [leaf_sum(p, lambda k: int(k == j)) for j in range(p+1)] == [
            hist[j] for j in range(p+1)]
        stats['permutations'] += sum(hist.values())
    for n, case in product(range(9), range(6)):
        graph = [[j for j in range(n) if j != i and rng.randrange(6) < case
                  for _ in range(1+rng.randrange(3))] for i in range(n)]
        order = tuple(rng.sample(range(n), n))
        alpha = (0, 16, 64)[case % 3]

        def row():
            return [rng.randint(-2, 2) for _ in order]

        u, v = row(), row()
        p = (n+case) % 4
        check_case(graph, order, [[row()] for _ in range(p)], False, True, 2, u, v, alpha, stats)
        for i in range(n):
            if rng.randrange(2):
                graph[i].append(i)
        for diag in (False, True):
            shape = [(), (0,), (1,), (0, 2), (1, 1, 1), (2, 1, 0)][case]
            paths = [[row() for _ in range(k)] for k in shape]
            check_case(graph, order, paths, diag, False, 2, u, v, alpha, stats)
    check_case([[0]], (0,), [[]], True, False, 0, [0], [0], 0, stats)
    # The third row is the difference of the first two. The six-cycle
    # has a full-rank crossing block with Gram determinant four.
    directed = [[3, 4], [4], [3], [1], [2], []]
    check_case(directed, tuple(range(6)), [[[1]*6]], True, False, 1, [1]*6, [1]*6, 16, stats)
    cycle = [[3, 4], [3, 5], [4, 5], [0, 1], [0, 2], [1, 2]]
    complete = [[j for j in range(6) if i != j] for i in range(6)]
    for graph, p in ((cycle, 3), (complete, 3), (complete, 4)):
        check_case(graph, tuple(range(6)), [[[1]*6] for _ in range(p)], False, True,
                   1, [1]*6, [1]*6, 16, stats, copies=True)
    assert stats['negative_words'] and stats['excluded_two'] and stats['edge_sets']
    print('measured', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
