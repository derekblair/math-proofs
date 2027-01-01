"""Small exhaustive tests of the prescribed star, plus the transfer arithmetic."""
from itertools import combinations


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s-1) & mask


def independent(rows, mask):
    while mask:
        v = mask.bit_length()-1
        mask ^= 1 << v
        if rows[v] & mask:
            return False
    return True


def paint(g, lone, x, exceptional):
    """Insert the remaining vertices in numerical order."""
    n = len(g)
    neighbors = g[x]
    done = exceptional | neighbors
    red = [g[v] & neighbors if neighbors >> v & 1 else 0 for v in range(n)]
    blue = [(g[v] & done) ^ red[v] if done >> v & 1 else 0 for v in range(n)]
    for v in range(n):
        if done >> v & 1:
            continue
        links = g[v] & done
        for part in subsets(links & ~lone[v]):
            if independent(red, part) and independent(blue, links ^ part):
                break
        else:
            raise AssertionError((g, x, exceptional, v))
        red[v], blue[v] = part, links ^ part
        for u in range(n):
            if links >> u & 1:
                (red if part >> u & 1 else blue)[u] |= 1 << v
        done |= 1 << v
    assert not red[x]
    for v in range(n):
        assert not red[v] & blue[v] and red[v] | blue[v] == g[v]
        assert independent(red, red[v]) and independent(blue, blue[v])


def test_graphs(n):
    """Try every center, alone and with every permitted second exception.

    In a failed transfer the exceptional vertices are pairwise joined
    by lone edges and each has at most one, hence there are at most two.
    Include nonadjacent pairs as a control for the stronger start lemma.
    """
    edges = list(combinations(range(n), 2))
    cliques = [sum(1 << edges.index(e) for e in combinations(c, 2))
               for c in combinations(range(n), 4)]
    seen = tests = 0
    for mask in range(1 << len(edges)):
        if any(mask & c == c for c in cliques):
            continue
        seen += 1
        g = [0]*n
        for i, (v, w) in enumerate(edges):
            if mask >> i & 1:
                g[v] |= 1 << w
                g[w] |= 1 << v
        lone = [sum(1 << w for w in range(n) if g[v] >> w & 1 and not g[v] & g[w])
                for v in range(n)]
        for x in range(n):
            for y in range(n):
                if g[x] >> y & 1 and not lone[x] >> y & 1:
                    continue
                paint(g, lone, x, (1 << x) | (1 << y))
                tests += 1
    print('order', n, 'K4-free graphs', seen, 'center and exceptional set tests', tests)


def arithmetic():
    for r in (41, 42):
        for n, k, m in ((r-7, 8, r-12), (r, 9, r-5)):
            assert n-m == 5
            high = []
            for q in range(k+1):
                for lone in range(q+1):
                    for red in range(q-lone+1):
                        a, b = red+lone, q-red
                        if min(a, b) >= n-m and q-lone >= 8:
                            high.append((q, lone, a, b))
                            assert n-2-a-a >= r-12 and n-2-b-b >= r-12
            assert high == ([(9, 1, 5, 5)] if k == 9 else [])
            print('residual', n, 'high degree cases', high)
        for n, m, limit in ((r+7, r, 8), (r-1, r-7, 7)):
            for q in range(limit+1):
                retain = 0 if q <= 4 else 1 if q <= 6 else 2
                assert n-1-q+retain >= m
        assert r+7-1-9+3 == r and r+7-1-9+2 == r-1 and 10-1-2 == 7
    for n, k, a, b, cuts in ((27, 7, 11, 95, {19: 37, 20: 45, 21: 50, 22: 57, 23: 66}),
                              (29, 7, 17, 84, {21: 53, 22: 57, 23: 66})):
        assert (n-a)*2*{27: 80, 29: 101}[n] < n*b
        for d in range(k+1):
            q = n-d-1
            assert q >= 24 or a*d+b <= 2*cuts[q]+2*d*d
    print('anchor costs and both six-row supporting lines passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    arithmetic()
    for order in range(1, 7):
        test_graphs(order)
