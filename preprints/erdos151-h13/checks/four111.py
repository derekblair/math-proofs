"""Exclude a blank of degree four at 27/85 without any degree windows.

The four neighbors select one private per group. In each group call
that vertex 0. In addition to a full matching, each private relation
has a matching on the remaining threes. Normalize the latter along
AB, AC, AD. The selected vertices are never adjacent to one another.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import short_pockets as p


def mass(r):
    return sum(map(int.bit_count, r))


def relations():
    """Every relation has at least five entries. Each triple has at
    least four contacts, so a triple of gap at most four has at most
    20 private edges. A single relation then needs at most ten.
    """
    for n in range(5, 11):
        for edges in combinations(range(1, 16), n):
            bits = sum(1 << i for i in edges)
            r = tuple(bits >> (4*i) & 15 for i in range(4))
            if any(all(r[i] >> j & 1 for i, j in enumerate(a, 1))
                   for a in permutations(range(1, 4))) and any(
                    all(r[i] >> j & 1 for i, j in enumerate(a)) for a in p.PERMS):
                yield r


def normalized(r):
    return all(r[i] >> i & 1 for i in range(1, 4))


def possible(a, b, c):
    """There is no triangle through the first group."""
    return not any(b[i] & c[j] for i, j in product(range(4), repeat=2) if a[i] >> j & 1)


def contacts(a, b, c, limit):
    """Test cap six, then cap five on deleting the selected privates."""
    g = [0]*12
    for r, (s, t) in zip((a, b, c), combinations(range(3), 2)):
        for i, j in product(range(4), repeat=2):
            if r[i] >> j & 1:
                p.link(g, 4*s+i, 4*t+j)
    assert p.triangle_free(g)
    x = sum(map(mass, (a, b, c)))
    for masks, y in p.contacts(g, (24+limit-x)//2):
        h = g+[0]*3
        for i, mask in enumerate(masks):
            for j in range(4):
                if mask >> j & 1:
                    p.link(h, 4*i+j, 12+i)
        keep = (1 << 15)-1-0x111
        if not any(s.bit_count() == 6 and s & keep == s for s in p.independent_masks(h)):
            yield x+2*y-24


@lru_cache(None)
def gaps(a, b, c):
    return set(contacts(a, b, c, 4))


def main():
    table = defaultdict(list)
    root = defaultdict(list)
    for r in relations():
        table[mass(r)].append(r)
        if normalized(r):
            root[mass(r)].append(r)
    print('relations by size 5..10', *map(len, table.values()))
    print('normalized', *map(len, root.values()))
    first = defaultdict(set)
    seen = Counter()
    hits = Counter()
    # x+2y<=26 implies x<=18. Enumerate every such triple.
    for i, j in product(range(5, 9), repeat=2):
        for a, b in product(root[i], root[j]):
            for k in range(5, 19-i-j):
                for c in table[k]:
                    if not possible(a, b, c):
                        continue
                    seen[i+j+k] += 1
                    for gap in contacts(a, b, c, 2):
                        assert gap == 2 and i+j+k == 16
                        first[a].add((b, c))
                        hits[gap] += 1
    print('private triples by size 15..18', *[seen[i] for i in range(15, 19)])
    print('gap two, records, first relations, private triples',
          hits[2], len(first), sum(map(len, first.values())))
    # Sum of gaps is 10-2k. All four are at least two. Hence two
    # triples ABC, ABD have gap two. Each remaining gap is at most four.
    count = Counter()
    for ab, options in first.items():
        for (ac, bc), (ad, bd) in combinations_with_replacement(sorted(options), 2):
            count['join'] += 1
            limit = 20-max(mass(ac)+mass(ad), mass(bc)+mass(bd))
            for n in range(5, limit+1):
                for cd in table[n]:
                    if not possible(ac, ad, cd) or not possible(bc, bd, cd):
                        continue
                    count['cd'] += 1
                    third = gaps(ac, ad, cd)
                    if third:
                        count['third'] += 1
                        last = gaps(bc, bd, cd)
                        if last:
                            count['fourth'] += 1
                            assert third == last == {4}
    assert hits == {2: 108} and len(first) == 15 and sum(map(len, first.values())) == 36
    assert count == dict(join=120, cd=378, third=108, fourth=66)
    print('joins, CD relations, third, fourth, correct sum',
          count['join'], count['cd'], count['third'], count['fourth'], 0)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB four111.py')
    main()
