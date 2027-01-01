from functools import lru_cache
from itertools import product

@lru_cache(None)
def shapes(size):
    if size == 1:
        return (None,)
    return tuple((a, b) for i in range(1, size)
                 for a in shapes(i) for b in shapes(size-i))

def branch(t, colors, depth=0):
    # Literal choices, returning admissible slot colors and signed ports.
    if t is None:
        c = next(colors)
        return {c}, [c ^ depth]
    l, ll = branch(t[0], colors, depth ^ 1)
    r, rr = branch(t[1], colors, depth ^ 1)
    return {p for p in (0, 1)
            for a, b in product(l, r) if not a == b == p}, ll+rr

count = bad = 0
for total in range(3, 9):
    for i in range(1, total-1):
        for j in range(1, total-i):
            for ts in product(shapes(i), shapes(j), shapes(total-i-j)):
                for bits in product((0, 1), repeat=total):
                    it = iter(bits)
                    sub = [branch(t, it) for t in ts]
                    actual = any(not x == y == z for x, y, z in
                                 product(*(part[0] for part in sub)))
                    expected = len(set(c for part in sub for c in part[1])) == 2
                    assert actual == expected, (ts, bits)
                    count += 1
                    bad += not actual

for s in range(3, 13):
    for bits in product((0,1), repeat=s):
        col = [(i & 1) ^ (bits[0] ^ 1) for i in range(s)]
        assert all(not col[i-1] == col[i] == bits[i] for i in range(s))
print(f"exact tree-choice replays {count}, infeasible {bad}; all fixed boundaries of cycles 3..12")
