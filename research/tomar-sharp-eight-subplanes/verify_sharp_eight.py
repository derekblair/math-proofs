"""Validate the literal 40-point design and enumerate EVERY order-three subplane."""
from collections import Counter
from itertools import combinations
from pathlib import Path

P = set(range(40))
lines = tuple(tuple(map(int, s.split())) for s in
              Path(__file__).with_name("sharp-eight.txt").read_text().splitlines())
assert len(lines) == 130 and len(set(lines)) == 130
assert all(len(q) == len(set(q)) == 4 and set(q) <= P and tuple(sorted(q)) == q
           for q in lines)
join = {}
for l in lines:
    for a, b in combinations(l, 2):
        assert (a, b) not in join
        join[a, b] = frozenset(l)
assert len(join) == 780
def line(a, b):
    return join[min(a, b), max(a, b)]

# Every noncollinear triple a,b,c of a PG(2,3) subplane determines
# the whole plane: the four distinct lines from a to the opposite line
# cover 1+4*3=13 points. Thus no prior subplane list is trusted.
planes = set()
for a, b, c in combinations(sorted(P), 3):
    if a in line(b, c):
        continue
    fan = frozenset().union(*(line(a, d) for d in line(b, c)))
    assert len(fan) == 13
    if all(line(s, t) <= fan for s, t in combinations(fan, 2)):
        planes.add(fan)
assert len(planes) == 8
assert all(len(A & B) == 4 and A & B == line(*sorted(A & B)[:2])
           for A, B in combinations(planes, 2))
loads = Counter(sum(frozenset(l) <= A for A in planes) for l in lines)
assert loads == {0: 54, 1: 48, 2: 28}
print("PASS: an exact S(2,4,40), 8 total order-three subplanes, "
      "28 shared / 48 unmatched / 54 external lines; maximum line load is 2.")
