"""Finish a uniform array with positive signs and given translations."""
from collections import Counter
from itertools import combinations, product

F = range(3)


def forms(u, i):
    return u, i, (i+u) % 3, (i-u) % 3


def transversal_rows(q):
    # Encode the 36 affine points by 9*column + 3*label + inner digit.
    for u, i, a, b in product(F, repeat=4):
        shift = (0, 0, *q[6*u+2*i:6*u+2*i+2])
        yield tuple(9*c + 3*j + (h+k) % 3
                    for c, (j, h, k) in enumerate(zip(forms(u, i), forms(a, b), shift)))


def affine_blocks():
    # Direction 3 is the marked direction. Points 36..39 are on the axis.
    for c, d, h in product(range(4), range(4), F):
        yield (36+d, *(9*c+3*i+j for i, j in product(F, repeat=2)
                       if (i if d == 3 else j-d*i) % 3 == h))


def transversals(rows):
    points = [sum(1 << x for x in r) for r in rows]

    def visit(k, picked, used):
        if k == 9:
            yield picked
            return
        for i in range(9*k, 9*k+9):
            if not used & points[i]:
                yield from visit(k+1, picked+(i,), used | points[i])
    return list(visit(0, (), 0))


def partitions(graphs):
    through = [[] for _ in range(81)]
    for i, part in enumerate(graphs):
        mask = sum(1 << x for x in part)
        for x in part:
            through[x].append((i, mask))

    def visit(picked, left):
        if not left:
            yield picked
            return
        first = (left & -left).bit_length()-1
        for i, mask in through[first]:
            if left & mask == mask:
                yield from visit(picked+(i,), left ^ mask)
    yield from visit((), (1 << 81)-1)


def candidates(rows, lines):
    # Index by the six occupied positions, one lookup per column.
    lookup = [{} for _ in range(4)]
    for n, line in enumerate(lines):
        triple = sum(1 << (t % 9) for t in line[1:])
        lookup[n//12][511 ^ triple] = (81+n, line[0])
    points = [tuple(1 << (x % 9) for x in r) for r in rows]

    def visit(cells, picked, used):
        if not cells:
            if any(mask not in col for mask, col in zip(used, lookup)):
                return
            affine, directions = zip(*(col[mask] for mask, col in zip(used, lookup)))
            if len(set(directions)) == 4:
                yield picked + affine
            return
        for k in range(9*cells[0], 9*cells[0]+9):
            if all(not a & b for a, b in zip(used, points[k])):
                yield from visit(cells[1:], picked+(k,),
                                 tuple(a | b for a, b in zip(used, points[k])))

    for c, h in product(range(4), F):
        cells = [j for j in range(9) if (rows[9*j][c] % 9)//3 != h]
        assert len(cells) == 6
        yield from visit(cells, (), (0,)*4)


def finish(q):
    rows = list(transversal_rows(q))
    lines = list(affine_blocks())
    blocks = [set(b) for b in rows + lines]
    assert len({tuple(sorted(p)) for b in blocks for p in combinations(b, 2)}) == 774
    graphs = transversals(rows)
    choices = list(candidates(rows, lines))
    hit = {(i, j): 0 for i, j in combinations(range(129), 2)
           if blocks[i].isdisjoint(blocks[j])}
    assert len(hit) == 5184 and len(set(choices)) == len(choices)
    for n, c in enumerate(choices):
        assert tuple(sorted(c)) == c
        for p in combinations(c, 2):
            hit[p] |= 1 << n
    invalid = []
    for graph in graphs:
        mask = 0
        for p in combinations(graph, 2):
            mask |= hit[p]
        invalid.append(mask)
    affine = [b for (i, j), b in hit.items() if i >= 81]
    mixed = [b for (i, j), b in hit.items() if i < 81 <= j]
    internal = [(p, b) for p, b in hit.items() if p[1] < 81]
    counts = Counter()
    for parts in partitions(graphs):
        alive = (1 << len(choices))-1
        for i in parts:
            alive &= ~invalid[i]
        if any(not a & alive for a in affine):
            counts["affine"] += 1
            continue
        if any(not a & alive for a in mixed):
            counts["mixed"] += 1
            continue
        fixed = {p for i in parts for p in combinations(graphs[i], 2)}
        if any(not a & alive and p not in fixed for p, a in internal):
            counts["rows"] += 1
            continue
        tags = [sum(1 << x for x in c[:6]) for i, c in enumerate(choices) if (alive >> i) & 1]
        for graph in graphs:
            if any(p in fixed for p in combinations(graph, 2)):
                continue
            witness = sum(1 << x for x in graph)
            if all((witness & m).bit_count() in (0, 1, 6) for m in tags):
                counts["nine"] += 1
                break
        else:
            raise AssertionError(("surviving partition", q, parts))
    print("Candidates, transversals, partitions, first failure",
          len(choices), len(graphs), sum(counts.values()), counts)
    if not any(q):
        assert counts == dict(affine=51840, mixed=11664, rows=144, nine=18)
    else:
        assert counts == dict(affine=375)
