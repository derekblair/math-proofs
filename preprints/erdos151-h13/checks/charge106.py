"""External checks for the four 131-edge comparisons without a floor at six.

Assume triangle freedom, independence cap eight and deletion floors of
76 at seven and 69 at eight. The separate loss106.py supplies b <= 2
after the exclusion of degrees below six. The local restoration floors
used by prices106.py and the spare and contact counts remain inputs.
"""
from itertools import combinations, combinations_with_replacement


def no_low():
    """Truncate each neighbor loss at two. A six can now have load zero."""
    patterns = 0
    for d in range(9):
        assert d*min(2, 8-d) + 7*d + 11*(d <= 5) + 2*(d == 6) <= 56
        for losses in combinations_with_replacement(range(9), d):
            cut = 131 - 8*d + sum(losses)
            if (d == 7 and cut < 76) or (d == 8 and cut < 69):
                continue
            u = sum(min(2, j) for j in losses)
            assert d + (d <= 5) <= u + 6
            if d == 7 and u == 1:
                assert losses.count(1) == 1
            patterns += 1

    # Degree sum 262 means total deficit ten. For a vertices below six
    # the load sum lies between 58+a and 70-11a-2b by the two lines.
    assert 8*34 - 262 == 10
    assert 262 - 6*34 == 58 and 56*34 - 7*262 == 70
    low = []
    for n in range(1, 11):
        for losses in combinations_with_replacement(range(1, 9), n):
            if sum(losses) != 10:
                continue
            a = sum(j >= 3 for j in losses)
            b = losses.count(2)
            total = sum((8-j)*min(2, j) for j in losses)
            if a and 58+a <= total:
                assert 58+a == total == 70-11*a-2*b
                low.append(losses)
    # Equality forces load one on every seven, hence an odd internal
    # degree sum on the seven sevens.
    assert patterns == 24307 and low == [(1,)*7 + (3,)] and low[0].count(1) % 2 == 1
    print('neighbor multisets', patterns, 'low degree patterns before parity', len(low))


def hits():
    """Every six has a neighbor in T or a rich eight as neighbor."""
    for u in range(9):
        for v in range(9-u):
            load = 2*u+v
            if load >= 3:
                assert u <= load-2
            elif u:
                assert (u, v) == (1, 0)
    # Otherwise the six neighbors are independent eights seeing no
    # other member of T. Even six vertices of T outside the given six
    # contain an independent triple, giving nine independent vertices.
    assert (10-2)-1 >= 6 and 6+3 > 8
    edges = {e: 1 << i for i, e in enumerate(combinations(range(6), 2))}
    triples = [sum(edges[e] for e in combinations(t, 2)) for t in combinations(range(6), 3)]
    free = 0
    for g in range(1 << len(edges)):
        if not any(g & t == t for t in triples):
            assert any(not g & t for t in triples)
            free += 1
    assert free == 5789
    print('triangle-free labeled graphs on six vertices with an independent triple', free)


def charges():
    """m counts ordered links in T. k and w count links from sixes to
    T and to rich eights respectively. Include tuples with k+w>6b
    to test the implication from the stated scalar constraints alone.
    """
    tuples = []
    for b in range(3):
        sevens = 10-2*b
        eights = 34-b-sevens
        assert 6*2*b+7*sevens-2*eights == 22-4*b
        for m in range(0, 23, 2):
            for k in range(23):
                for w in range(23):
                    if m+k+w+4*b > 22 or k+sevens > m or b > k+w:
                        continue
                    K = max(b, k+min(max(0, b-1), w))
                    M = 2*((22-4*b-K)//2)
                    assert M >= m and max(b, k) <= K <= k+w
                    assert K+10 <= M+2*b and M+K+4*b <= 22
                    tuples.append((b, m, k, w, M, K))
    assert len(tuples) == 241
    print('scalar tuples', len(tuples), 'all rounded bounds pass')
    return tuples


def compare(t, p, tuples):
    """Test the extremal Upper and Lower terms of RamseyEndpoint100.

    The blank and internal edge sums are doubled. The lower comparison
    is weakest at minimum gain and minimum weighted blank contacts.
    """
    c = 2*t+p-28
    gain = 29 if t == 2 else 43-p
    gaps = []
    for b, m, k, w, M, K in tuples:
        for a in range(5-t):
            for r in range(5-t-a):
                if c+r > b:
                    continue
                inside = (M, M+2*(K-r), M+2*K+2)[c]
                if c == 1:
                    # Each spare double missing T spends at least one
                    # of w. Only the links to T of the triple cost extra.
                    for links in range(max(0, r-w), k+1):
                        assert k-links <= K-r and m+2*(k-links) <= inside
                elif c == 2:
                    assert m+2*k+2 <= inside
                else:
                    assert m <= inside
                contacts = 2 if t == 2 and r == 2 else 3 if t == 3 and a+r == 1 else 0
                upper = inside + 2*t-2 - 2*contacts
                lower = 2*(gain-(8 if t == 2 else 50-2*p)-4*a-7*r)
                assert lower > upper
                gaps.append(lower-upper)
    print('profile', (t, p, 40), 'bounds', len(gaps), 'least doubled gap', min(gaps))
    return len(gaps), min(gaps)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    no_low()
    hits()
    data = charges()
    for t, p, count, gap in [(2, 24, 986, 2), (3, 22, 595, 2), (3, 23, 263, 4), (3, 24, 74, 8)]:
        assert compare(t, p, data) == (count, gap)
