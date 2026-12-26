"""Finite inverse and stack checks. Run with python3 -B and assertions."""
from collections import Counter, deque
from functools import cache
from itertools import product
from random import Random

from check_archive import c
from check_deferred import invert, stream
from check_direct import costs, write
from check_ram import Engine, Ram, pop, push
from check_shared import dimensions, inverse
from check_tiled import coefficients


# A frame is (size, body), a sequence is (None, left, right).
def seq(x, y):
    return None, x, y


def copies(p, k):
    q = ()
    for _ in range(k):
        q = seq(p, q)
    return q


def crop(d):
    m, plan = 1, (0, ())
    while m < d:
        plan = 50*m*m, copies(plan, 48)
        m *= 4
    return m*m, plan


@cache
def plan(d):
    if d == 1:
        return 0, ()
    sub, square = plan(d//2), crop(d)
    return 31*d*d, seq(copies(seq(sub, copies(square, 2)), 3),
                       seq(sub, copies(square, 12)))


def compile_plan(p, stream):
    if not p:
        return 1
    if p[0] is None:
        return 1+compile_plan(p[2], stream)+compile_plan(p[1], stream)
    stream.appendleft(("pop", p[0]))
    nodes = 1+compile_plan(p[1], stream)
    stream.appendleft(("push", p[0]))
    return nodes


def replay(p, ram, stats):
    stream = deque()
    visits = compile_plan(p, stream)
    assert list(stream) == ram.trace
    high = x = bill = 0
    for action, n in stream:
        x, fee = push(ram.L, ram.cap, x, n) if action == "push" else pop(ram.L, x, n)
        high = max(x, high)
        bill += fee
    assert (x, high, bill, len(stream)) == (0, ram.cap, ram.bill, ram.steps)
    charge = visits+2*(ram.L+1)*len(stream)+bill+1
    assert charge <= 2+(4*ram.L+8)*ram.steps
    stats.update(control=charge, visits=visits, instructions=len(stream))


def check(A, engine, alias):
    q, d, stats = engine.q, len(A), engine.stats
    space, steps, spare, unused = inverse(engine.B, d)
    cols, moves = costs(engine.B, c(d))
    out = 1 if alias else 2+d*d
    a = Ram(c(space+1), out+d*d+3, space)
    view = a.store(1, d, d, lambda i, j: A[i][j])
    before = a.data.copy()
    a.accesses = 0
    crops, pivots = stats['crops'], stats['pivots']
    read = engine.quadrant(a, d, view, out)
    assert a.accesses <= a.moves
    assert (a.cols, a.moves, a.steps) == (cols-spare, moves-unused, steps)
    assert stats['crops']-crops == 18*(stats['pivots']-pivots)
    assert before[:out] == a.data[:out] and before[out+d*d:a.base] == a.data[out+d*d:a.base]
    assert before[a.base+space:] == a.data[a.base+space:]
    replay(plan(d), a, stats)
    a.data[a.base:a.base+space] = [-1]*space
    X = [[read(i, j) for j in range(d)] for i in range(d)]

    def mul(U, V):
        return [[sum(u*v for u, v in zip(row, col, strict=True)) % q for col in zip(*V)]
                for row in U]

    assert mul(mul(A, X), A) == A
    det, ref = invert(A, q)
    if det:
        assert X == ref
    stats.update(cases=1, singular=not det, alias=alias, binary=q == 2, accesses=a.accesses-d*d)


def directory_plan(directory, depth):
    rows = iter(directory)

    def block():
        src, _, _, ids, _ = next(rows)
        x, s = len(src), len(ids)
        d = 1 << c(s)
        t = (x+s-1)//s if s else 0
        return 2*x*s+d*d+(t+2)*s*s, seq(plan(d), copies(crop(s), t))

    def tree(h):
        if not h:
            return ()
        return seq(seq(tree(h-1), tree(h-1)), seq(block(), block()))

    result = tree(depth)
    assert next(rows, None) is None
    return result


def opener(tensor):
    def open_tape(graph, archive, old, q, b, alpha, stats):
        n = len(graph)
        directory, tape, L = archive
        engine = Engine(n, q, b, tensor, stats)
        cap = max((dimensions(engine.B, len(src), len(ids))[0]
                   for src, _, _, ids, _ in directory), default=0)
        ram = Ram(c(2+522*n*n), len(tape), cap)
        size = len(tape)+cap
        r = max((len(row[3]) for row in directory), default=0)
        assert size <= c(n)*n*r+1+522*n*r
        ram.data[:size] = [0]*size
        for src, _, D, ids, code in directory:
            assert D % q and code >> L == len(src)*len(ids)
            engine.place(ram, len(src), ids, tape, code % (1 << L), alpha)
        replay(directory_plan(directory, c(n)), ram, stats)
        ram.data[len(tape):size] = [-1]*cap
        edges = {}
        for (src, dst, D, ids, code), ref in zip(directory, old, strict=True):
            offset, s = code % (1 << L), len(ids)
            columns = []
            for j, key in enumerate(ids):
                f = {v: ram.data[offset+i*s+j] for i, v in enumerate(src)}
                assert all(f[v]*D % q == ref[3][1][i][j] % q for i, v in enumerate(src))
                columns.append((f, {v: int(v in graph[src[key]]) for v in dst}))
            for i, j in product(src, dst):
                assert sum(f[i]*g[j] for f, g in columns) % q == int(j in graph[i])
            edges[src, dst] = columns
        stats.update(openings=1, initial_words=size, at_two=q == 2)
        return edges
    return open_tape


def check_streams(tensor):
    stats, rng = Counter(), Random(18245)
    opening = opener(tensor)
    for n in range(8):
        order = tuple(rng.sample(range(n), n))
        graph = [[j for j in order if i != j and rng.randrange(3)
                  for _ in range(1+rng.randrange(2))] for i in range(n)]
        for mode in ('off_diagonal', 'diagonal', 'inject'):
            stream(graph, order, tensor, rng, stats, mode, 16, prepare=write, opening=opening)
    for n in (5, 6, 7):
        graph = [[j for j in range(n) if j != i] for i in range(n)]
        stream(graph, tuple(range(n)), tensor, rng, stats, 'copies', 16, prepare=write, opening=opening)
    assert stats['banks'] == stats['openings']
    assert stats['scalar_products'] == stats['crops']+47*stats['tensor_nodes']
    assert all(stats[k] for k in ('negative', 'at_two', 'two_excluded', 'empty', 'edge_sets'))
    print('addressed streams', stats)


def main():
    stats, tensor, rng = Counter(), coefficients(), Random(18244)
    for q in (2, 3, 7, 101):
        e = Engine(8, q, 7, tensor, stats)
        for d in (1, 2, 4, 8):
            if d <= 2 and q <= 3:
                cases = ([list(a[i:i+d]) for i in range(0, d*d, d)]
                         for a in product(range(q), repeat=d*d))
            else:
                M = [[rng.randrange(q) for _ in range(d)] for _ in range(d)]
                cases = [M, M[:-1]+[M[0]] if d > 1 else [[0]],
                         [[int(i+j == d-1) for i in range(d)] for j in range(d)]]
            for i, A in enumerate(cases):
                check(A, e, i % 2 == 0)
    assert stats['scalar_products'] == stats['crops']+47*stats['tensor_nodes']
    assert stats['crops'] == 18*stats['pivots']
    for n in [*range(257), *(2**j+e for j in range(9, 65) for e in (-1, 0, 1))]:
        H = c(n)
        for alpha in (0, 16, 64):
            width = max(alpha, c(H*n*n+2+522*n*n))
            assert width <= max(alpha, 10+3*H)
            assert H*n*n+1+522*n*n < 1 << width
            stats['widths'] += 1
    print('inverse', stats)
    check_streams(tensor)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
