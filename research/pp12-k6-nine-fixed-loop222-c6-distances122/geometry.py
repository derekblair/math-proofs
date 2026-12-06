"""Literal dihedral orbit classification of all disjoint loop pairs on a C6."""
from collections import defaultdict
from itertools import combinations, product

V = set(range(6))
E = list(combinations(sorted(V), 2))
by_key = defaultdict(set)
for word in combinations(E, 3):
    if sorted(sum(word, ())) != sorted(V):
        continue
    key = tuple(sorted(min(v-u, 6+u-v) for u, v in word))
    by_key[key].add(word)
assert {k: len(v) for k, v in by_key.items()} == {
    (1,1,1): 2, (1,1,3): 3, (1,2,2): 6, (2,2,3): 3, (3,3,3): 1
}
for key, words in sorted(by_key.items()):
    representative = min(words)
    orbit = set()
    for sign, shift in product((-1, 1), range(6)):
        p = lambda v: (sign*v+shift)%6
        orbit.add(tuple(sorted(tuple(sorted((p(u), p(v)))) for u,v in representative)))
    assert orbit == words
    print(key, len(words), representative)
