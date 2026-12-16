"""Independently reconstruct the rows, output masks and tapes of the Lean catalog.

This is a reader of data files only. No Lean source or Python from the
original search is evaluated. Pass the TomarPencil source directory by path.
"""

import ast
import re
import sys
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

NINE = range(9)
THREE = range(3)
EDGES = tuple((i, j) for i, j in combinations(NINE, 2) if i // 3 != j // 3)
ENDPOINTS = tuple((1 << i) | (1 << j) for i, j in EDGES)
STARS = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))


def indices(bits):
    while bits:
        flag = bits & -bits
        yield flag.bit_length() - 1
        bits ^= flag


@cache
def grids(packet):
    """Use row and column permutations to put the least edge in the corner."""
    result = []
    edges = set(indices(packet))

    def extend(prefix, unused):
        pos = len(prefix)
        if pos == 9:
            result.append(prefix)
            return
        for edge in sorted(unused):
            if pos == 2 and edge < prefix[1] or pos == 6 and edge < prefix[3]:
                continue
            if any(ENDPOINTS[edge] & ENDPOINTS[other]
                   for i, other in enumerate(prefix)
                   if pos // 3 == i // 3 or pos % 3 == i % 3):
                continue
            extend(prefix + (edge,), unused - {edge})

    extend((min(edges),), edges - {min(edges)})
    return result


def chart(packets, ordinal):
    result = []
    for packet in reversed(packets):
        ordinal, digit = divmod(ordinal, len(grids(packet)))
        result.append(grids(packet)[digit])
    assert ordinal == 0
    return tuple(reversed(result))


def catalog(src):
    data = (src / "Catalog.lean").read_text()
    pattern = r"⟨\(([\d,]+)\),(\d+),(\[.*?\])⟩"
    entries = re.findall(pattern, data, re.DOTALL)
    assert len(entries) == 322
    for packets, ordinal, lists in entries:
        masks = tuple(map(int, packets.split(",")))
        yield chart(masks, int(ordinal)), ast.literal_eval(lists)


@cache
def slots(grid, transpose):
    """For a cell and an unused zero, which slots can host the zero?"""
    side = [i % 3 if transpose else i // 3 for i in NINE]
    free = [(p, x) for p in THREE for x in NINE
            if all(x not in EDGES[edge] for i, edge in enumerate(grid) if side[i] == p)]
    assert len(free) == 9
    return [[tuple(k for k, (p, x) in enumerate(free) if p != side[i] and x == y)
             for y in NINE] for i in NINE]


def candidates(board, star):
    a, b, c = board
    f, g, h = (slots(q, t) for q, t in zip(board, star))
    for i, j, k in product(NINE, repeat=3):
        used = ENDPOINTS[a[i]] | ENDPOINTS[b[j]] | ENDPOINTS[c[k]]
        if used.bit_count() != 6:
            continue
        cells = (1 << i) | (1 << (9+j)) | (1 << (18+k))
        pairs = (1 << (9*i+j)) | (1 << (81+9*i+k)) | (1 << (162+9*j+k))
        for x, y, z in permutations(indices(511 ^ used)):
            for l, m, n in product(f[i][x], g[j][y], h[k][z]):
                yield cells | (1 << (27+l)) | (1 << (36+m)) | (1 << (45+n)), pairs


def encode(rows):
    width = len(rows)
    assert width < 256
    columns = [0] * 54
    data = 0
    for j, (objects, _) in enumerate(rows):
        for i in indices(objects):
            columns[i] |= 1 << j
            data |= (i % 9) << (4 * ((i // 9) * width + j))
    conflicts = []
    for objects, _ in rows:
        bits = 0
        for i in indices(objects):
            bits |= columns[i]
        conflicts.append(bits)

    words = []

    @cache
    def visit(left, live):
        if not left:
            return 0, {0}
        pivot = min(indices(left), key=lambda x: (columns[x] & live).bit_count())
        choices = list(indices(columns[pivot] & live))
        assert len(choices) < 64
        address = len(words)
        words.append(pivot | (len(choices) << 6))
        words.extend([0, 0] * len(choices))
        found = set()
        for k, row in enumerate(choices):
            objects, pairs = rows[row]
            child, suffixes = visit(left ^ objects, live & ~conflicts[row])
            words[address + 2*k + 1] = row | ((child % 16) << 8)
            words[address + 2*k + 2] = child >> 4
            found.update(m | pairs for m in suffixes)
        return address, found

    root, masks = visit((1 << 54) - 1, (1 << width) - 1)
    visit.cache_clear()
    assert root == 0 and len(words) < 65536
    code = sum(x << (12*i) for i, x in enumerate(words))
    return sorted(masks), (width, data, code)


def check(src):
    saved = []
    for file in sorted(src.glob("ProjectionData*.lean")):
        triples = re.findall(r"⟨(\d+), (0x[0-9a-f]+), (0x[0-9a-f]+)⟩", file.read_text())
        saved.extend(tuple(int(s, 0) for s in t) for t in triples)
    tables = []
    count = 0
    for board, lists in catalog(src):
        results = [encode(list(candidates(board, star))) for star in STARS]
        results.sort(key=lambda t: len(t[0]))
        assert [m for m, _ in results] == lists
        count += sum(map(len, lists))
        tables.extend(t for _, t in results)
    assert tables == saved
    print(len(tables), "tables,", sum(t[0] for t in tables), "rows,", count, "masks")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
