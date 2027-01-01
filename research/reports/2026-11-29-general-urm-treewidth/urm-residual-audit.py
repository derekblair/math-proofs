"""Audit ordered reachable words, exact bit steps and the cut decision.

No Lean imports. With no arguments write the input cases. With one
argument verify the corresponding Lean receipts, including their order.
"""
from itertools import permutations, product
from pathlib import Path
import random
import sys


def cases():
    # 0 and 1 are the two unnamed nodes. Other even and odd labels
    # denote the input and output nodes for (label - 2) // 2.
    pairs = list(permutations(range(3), 2))
    for subset in product([False, True], repeat=len(pairs)):
        edges = [e for e, present in zip(pairs, subset) if present]
        for r in range(3):
            yield 0, r, edges
    rng = random.Random(19792)
    for p in (1, 2, 4):
        names = [0, 1, 2, 3, 2 ** (p + 1), 2 ** (p + 1) + 1]
        for i in range(48):
            edges = [(rng.choice(names), rng.choice(names)) for _ in range(i % 13)]
            if edges:
                edges.extend([edges[0], edges[-1][::-1]])
            yield p, rng.randrange(4), edges
    # First path 0-2-3-1. The second path needs 3-2.
    reroute = [(0, 2), (2, 3), (3, 1), (0, 4), (4, 3), (2, 5), (5, 1)]
    for r in range(5):
        yield 1, r, reroute
        yield 1, r, reroute * 2


def minimum(edges):
    vertices = sorted({x for e in edges for x in e} - {0, 1})
    return min(capacity(edges, {0} | {v for v, bit in zip(vertices, bits) if bit})
               for bits in product([0, 1], repeat=len(vertices)))


def capacity(edges, side):
    return sum(a in side and b not in side for a, b in edges)


def encode(p, x):
    tag = [x >= 2, x % 2]
    word = [max(0, x - 2) >> (i + 1) & 1 for i in range(p)]
    return ''.join('11' if b else '00' for b in tag + word)


def replay(p, r, edges):
    # Price the execution by word lengths. Whole transfers cost two
    # traversals and three control steps, even on an empty tape.
    def move(n):
        return 2 * n * (p + 2) + 3

    def turn(n):
        return n * (unit + 1) + 1

    def member(n):
        return n * (3 * unit + 1) + 1 + turn(n)

    unit = move(1)
    ticks = 0
    residual = edges.copy()
    for pushed in range(r + 1):
        ticks += 1 + move(2 * len(residual)) + unit
        unseen = residual.copy()
        reached = [0]
        history = []
        parents = {}
        while 1 not in reached:
            ticks += 1
            for j, (x, y) in enumerate(unseen):
                ticks += 1 + 2 * unit + 2 * member(len(reached))
                if x in reached and y not in reached:
                    ticks += turn(2 * j) + 4 * unit
                    unseen.pop(j)
                    reached.insert(0, y)
                    history.append((x, y))
                    parents[y] = x
                    break
                ticks += 2 * unit
            else:
                ticks += 1 + turn(2 * len(unseen))
                break
        ticks += move(2 * len(unseen))
        if 1 in reached:
            ticks += move(len(reached))
        if 1 not in reached or pushed == r:
            ticks += move(2 * len(residual)) + move(2 * len(history)) + 2 * unit
            if 1 in reached:
                return ticks, None
            # Pop each remaining unary mark, then take the empty exit.
            return ticks + (r - pushed) + 1, reached
        # Recover the path independently from a parent dictionary.
        ticks += unit
        v = 1
        path = []
        while v:
            path.append((parents[v], v))
            v = parents[v]
        ticks += len(history) * (1 + 5 * unit) + len(path) * unit + 1 + unit
        for x, y in reversed(path):
            j = residual.index((x, y))
            ticks += 1 + 2 * unit + j * (1 + 6 * unit) + 1 + 4 * unit + turn(2 * j) + 4 * unit
            residual.pop(j)
            residual.insert(0, (y, x))
        ticks += 1
    raise RuntimeError('exhausted budget without decision')


def expected(p, r, edges):
    ticks, reached = replay(p, r, edges)
    cap = minimum(edges)
    if (reached is not None) != (cap <= r):
        raise ValueError('decision disagrees with exhaustive cuts')
    if reached is not None:
        if 0 not in reached or 1 in reached or capacity(edges, reached) != cap:
            raise ValueError('incorrect minimum side')
        return f"{ticks} yes " + ''.join(encode(p, x) for x in reached)
    return f"{ticks} no -"


def main():
    fixtures = list(cases())
    if len(sys.argv) == 1:
        for p, r, edges in fixtures:
            print(p, r, *(x for pair in edges for x in pair))
        return
    if len(sys.argv) != 2:
        raise SystemExit('expected at most one receipt file')
    total = bits = success = 0
    lines = Path(sys.argv[1]).read_text().splitlines()
    for i, (case, receipt) in enumerate(zip(fixtures, lines, strict=True)):
        want = expected(*case)
        if receipt != want:
            raise ValueError(f'case {i} {case} expected {want!r}, received {receipt!r}')
        steps, yes, result = receipt.split()
        total += int(steps)
        if yes == 'yes':
            bits += len(result)
            success += 1
    print(f'PASS {len(fixtures)} multigraphs with budgets, {success} successful decisions, '
          f'{bits} reached bits, {total} exact steps, all cut minima by enumeration')


if __name__ == '__main__':
    main()
