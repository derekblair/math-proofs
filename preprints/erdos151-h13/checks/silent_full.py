"""Rule out a triple missing every blank on three full private groups.

Five blanks span two disjoint edges, numbered 01 and 23. With 23
private vertices, the other two full groups cost twelve contacts
and the remaining row costs five. After the four internal incidences,
at most nineteen contacts go to the three groups under consideration.
"""
from itertools import combinations_with_replacement, product


INDEPENDENT = tuple(u for u in range(32) if u & 3 != 3 and u & 12 != 12)
BLANKS = (1, 2, 4, 8, 16)


def patterns(cost):
    # Sort the four private vertices by their blank neighborhoods.
    # An independent set of blanks must hit at least its size in the
    # group, since adding all missed vertices gives at most four.
    for group in combinations_with_replacement(INDEPENDENT, 4):
        if sum(x.bit_count() for x in group) != cost:
            continue
        if all(sum(bool(x & u) for x in group) >= u.bit_count() for u in INDEPENDENT):
            yield group


def deletion(groups):
    # In the graph of five blanks and twelve private vertices the
    # independence cap is five by adjoining the silent triple. Delete
    # y and its neighbors. Every surviving x has degree at most four.
    for x, y in product(BLANKS, repeat=2):
        if x == y or x | y not in INDEPENDENT:
            continue
        private = sum((z & (x | y)) == x for group in groups for z in group)
        if private + (x != 16) > 4:
            return True
    return False


def four_and_three(g, h, k):
    # Keep two independent blanks, one from each edge. Choose p and q
    # missing both in different groups, sharing another blank. These
    # four are independent. A further vertex from each group misses
    # all four by row independence or a shared blank. Triangle freedom
    # supplies an independent pair among those three, giving six.
    # Within each group unequal masks guarantee distinct vertices.
    for x, y in product((1, 2), (4, 8)):
        a, b, c = [{z for z in group if not z & (x | y)} for group in (g, h, k)]
        for p, q in product(a, b):
            if (p & q and any(z & q for z in a-{p}) and
                    any(z & p for z in b-{q}) and any(z & p and z & q for z in c)):
                return True
    return False


def check():
    assert len(INDEPENDENT) == 18
    assert 8*5-4-2*6-5 == 19
    six, seven = tuple(patterns(6)), tuple(patterns(7))
    assert (len(six), len(seven)) == (6, 60)
    print('group patterns at six and seven contacts', len(six), len(seven))
    # If one group costs seven, put it last. Keep the first two ordered.
    for cost, last, counts in [(18, six, (180, 32, 4)), (19, seven, (2088, 56, 16))]:
        deleted = direct = swapped = 0
        for g, h, k in product(six, six, last):
            if deletion((g, h, k)):
                deleted += 1
            elif four_and_three(g, h, k):
                direct += 1
            else:
                assert four_and_three(g, k, h), (g, h, k)
                swapped += 1
        assert (deleted, direct, swapped) == counts
        print('contacts', cost, 'profiles', deleted+direct+swapped,
              'deletion', deleted, 'direct', direct, 'swapped', swapped)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check()
