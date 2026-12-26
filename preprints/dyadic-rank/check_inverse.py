"""Finite inverse and stack checks. Run with python3 -B and assertions."""
from collections import Counter, deque
from functools import cache
from itertools import product
from random import Random

from check_archive import c
from check_deferred import invert
from check_direct import costs
from check_ram import Engine, Ram, pop, push
from check_shared import inverse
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
    print('inverse', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
