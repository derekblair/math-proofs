"""Node counts of three searches for the spoke test on sample tables of 67.g.

The first two searches replicate the Lean definitions of RamseyRowMasks,
RamseyRowCheck and RamseySpokeBound: `rows`, `signatureAt` and `excludes`.
The third replicates RamseyColor102: the greedy colour classes, the
decreasing colour order, and the branch that ends when the remaining
classes are fewer than the clique size wanted. Assertions are on. The
script reads 67.g (digest pinned in replay101.sh) and writes one line per
table with the three counts. It never runs Lean and proves nothing; the
Lean soundness of the colour-bounded search is in RamseyColor102.lean.

  python3 -IB color102.py /prior/streams/67.g --page 0 --stride 12000
"""
import argparse
from hashlib import sha256
from pathlib import Path
import sys
import time

sys.setrecursionlimit(1000000)
DIGEST = '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
K, D = 7, 8


def walk(max_only, g, k, a, b, s, out):
    if k == 0:
        if not max_only or b == (1 << len(g)) - 1:
            out.append((a, s))
        return
    walk(max_only, g, k-1, a, b, s, out)
    if not (b >> (k-1)) & 1:
        walk(max_only, g, k-1, a | (1 << (k-1)), b | (1 << (k-1)) | g[k-1], s+1, out)


def rows(g):
    out = []
    walk(True, g, len(g), 0, 0, 0, out)
    return out


def signature_at(k, a, ts):
    r = 0
    for mask, size in reversed(ts):
        r <<= 1
        if size == k and mask & a == 0:
            r |= 1
    return r


def excludes(k, xs, nodes):
    """Lean `excludes`; counts filter element steps and scan iterations."""
    if k == 0:
        return False
    for i, x in enumerate(xs):
        tail = xs[i+1:]
        nodes[0] += len(tail)
        nodes[1] += 1
        if not excludes(k-1, [y for y in tail if (x & y) == 0], nodes):
            return False
    return True


def masks(xs):
    n = len(xs)
    return [sum(1 << j for j in range(n) if (xs[i] & xs[j]) == 0) for i in range(n)]


def bitset_dfs(mm, avail, k, nodes):
    """The `excludes` order with bit masks instead of filtered lists."""
    if k == 0:
        return False
    if avail == 0:
        return True
    nodes[0] += 1
    while avail:
        low = avail & -avail
        avail ^= low
        i = low.bit_length() - 1
        if not bitset_dfs(mm, avail & mm[i], k-1, nodes):
            return False
    return True


def grow(mm, c, q, u, acc, work):
    while q:
        work[0] += 1
        v = q.bit_length() - 1
        bit = 1 << v
        q = (q ^ bit)
        q &= ~mm[v]
        u ^= bit
        acc = [(v, c)] + acc
    return u, acc


def sort_classes(mm, u, work):
    c, acc = 0, []
    while u:
        c += 1
        u, cls = grow(mm, c, u, u, [], work)
        acc = cls + acc
    return acc


def no_clique(mm, avail, k, nodes, work):
    """RamseyColor102.noClique without fuel: a run that would exhaust the
    fuel raises instead of returning `none`."""
    if k == 0:
        return False
    if avail == 0:
        return True
    nodes[0] += 1
    return scan(mm, avail, k, sort_classes(mm, avail, work), nodes, work)


def scan(mm, avail, k, order, nodes, work):
    """RamseyColor102.scan: the head prunes, then the rest, then the neighbours."""
    if not order:
        return True
    (v, c), rest = order[0], order[1:]
    nodes[1] += 1
    if k > c:
        return True
    left = avail ^ (1 << v)
    return scan(mm, left, k, rest, nodes, work) and no_clique(mm, left & mm[v], k-1, nodes, work)


def main():
    if not __debug__:
        raise SystemExit('checks require assertions')
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('g', type=Path)
    ap.add_argument('--page', type=int, default=0, help='first cut page to take in full (24 tables)')
    ap.add_argument('--stride', type=int, default=12000, help='sample one table in every stride')
    a = ap.parse_args()
    data = a.g.read_bytes()
    assert sha256(data).hexdigest() == DIGEST
    lines = data.decode().splitlines()
    assert len(lines) == 613285
    chosen = sorted(set(range(24*a.page, 24*a.page+24)) | set(range(0, len(lines), a.stride)))
    print('tables', len(chosen), 'page', a.page, 'stride', a.stride)
    print('index rows 7-rows list-element-steps list-iterations bitmask-iterations '
          'colour-nodes colour-scan-steps colouring-steps seconds')
    print('every table has nonzero signatures and excludes8 = true (asserted, not printed)')
    totals = [0]*6
    worst = [0]*6
    for i in chosen:
        g = list(map(int, lines[i].split()))
        assert len(g) == 25
        t = time.time()
        ts = rows(g)
        xs = [signature_at(K, z[0], ts) for z in ts]
        assert all(x != 0 for x in xs)
        nodes = [0, 0]
        ok = excludes(D, xs, nodes)
        assert ok
        mm = masks(xs)
        n2 = [0]
        assert bitset_dfs(mm, (1 << len(xs)) - 1, D, n2)
        n3, work = [0, 0], [0]
        assert no_clique(mm, (1 << len(xs)) - 1, D, n3, work)
        dt = time.time() - t
        vals = nodes + n2 + n3 + [work[0]]
        counts = [len(ts), sum(1 for z in ts if z[1] == 7)] + vals
        totals = [x + max(y, 0) for x, y in zip(totals, vals)]
        worst = [max(x, y) for x, y in zip(worst, vals)]
        print(i, *counts, f'{dt:.2f}')
    print('totals', *totals)
    print('maxima', *worst)
    print('ratio list-element-steps / colour-nodes', f'{totals[0]/totals[2]:.1f}' if totals[2] else 'n/a')
    return 0


if __name__ == '__main__':
    sys.exit(main())
