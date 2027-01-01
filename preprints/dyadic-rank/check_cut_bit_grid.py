"""Replay modular selections in Lean and compare the generated depth grid.

With StoredFastLoopCost on LEAN_PATH use private scratch S. Hold the serial
build lock for the middle step.
python3 -B check_cut_bit_grid.py --emit > "$S/Grid.lean"
lean -M24576 -j1 -DElab.async=false --trust=0 -DwarningAsError=true "$S/Grid.lean" > "$S/grid"
python3 -B check_cut_bit_grid.py --verify "$S/grid"
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
from unittest.mock import patch

import check_cut_uniform_pivot as pivot
from check_cut_bank_acquire import encode
from check_cut_bit_compiler import Heap
from check_cut_pivot import rank


def cases():
    rng = Random(182117)
    for n in range(10):
        edges = [(x, y) for x in range(n) for y in range(n)
                 if x != y and rng.randrange(7) < n % 7]
        if n == 8:
            edges = [(x, y) for x in range(n) for y in range(n) if x % 4 != y % 4]
        pairs = edges + edges[::3] + [(n, x) for x in range(n)]
        if n != 8:
            rng.shuffle(pairs)
        for q in (3, 5):
            yield n, q, pairs


def measure(n, q, pairs, counts):
    heap = Heap()
    graph = pivot.Graph(heap, n, 3, 2, encode(n, 2, [0]*(5*n), pairs))
    rows = [list(graph.row(x)) for x in range(n)]
    h = max(0, n-1).bit_length()
    groups, table = defaultdict(list), {}
    stats, calls = Counter(), []
    old_batch, old_sort = pivot.batch, pivot.sort
    mark, peak, rational = 0, 0, 0

    def meter():
        assert (heap.reads+heap.writes) % 25 == 0
        return (heap.reads+heap.writes)//25

    def sort(mem, base, m):
        keys = [heap.peek(base+i) for i in range(m)]
        start = meter()
        result = old_sort(mem, base, m)
        sort.keys, sort.cost = keys, meter()-start
        return result

    def batch(g, base, a, t, prime, counters):
        nonlocal mark
        pool = [heap.peek(base+i) for i in range(a)]
        prep = meter()-mark
        before = counters['scanned']
        ids, k, transcript = old_batch(g, base, a, t, prime, counters)
        seen = counters['scanned']-before
        cost, mark = meter()-mark, meter()
        kept = [heap.peek(ids+i) for i in range(k)]
        assert not (Counter(kept)-Counter(pool))
        keys = [j*a+i for i, x in enumerate(pool) for j in rows[x] if j in t]
        assert keys == sort.keys and seen == sum(len(rows[x]) for x in pool)
        key = (t.start, t.stop, tuple(pool), tuple(keys))
        assert table.setdefault(key, kept) == kept
        calls.append((pool, kept, len(keys), seen))
        m = len(keys)
        c = len({x//a for x in keys})
        moves = 2*m*max(0, m-1).bit_length()
        spare = m if m > 1 else 0
        tests = sort.cost-spare-moves
        probes = (c-k)*a + sum(pool.index(x)+1 for x in kept)
        guards = m + max(0, c-1)
        assert prep <= 2*a and 0 <= tests <= moves and probes <= a*c and k <= a
        support = 3*a+seen+m
        fixed = a*a+a+a+a*(a+1)+a
        measured = (prep+spare+moves+tests+fixed+c+guards+m+a*c+3*a*m
                    + probes+(4+2*a+4*a*a)*k)
        limit = 2*moves+5*m+10*a+4*a*a+5*a*m+4*a**3
        assert cost == support+measured and measured <= limit
        counts.update(batches=1, empty=int(not a), seen=seen, hits=m, pivots=k,
                      transfers=cost, support=support, allowance=support+limit)
        return ids, k, transcript

    def factor(s, t, i):
        nonlocal mark, peak, rational
        mark = meter()
        calls.clear()
        d, _, _ = pivot.factor(graph, s, t, q, stats)
        r = rank([rows[x] for x in s], t)
        assert d == rank([rows[x] for x in s], t, q) <= r
        counts.update(factors=1, rank_drops=int(d < r))
        rational = max(rational, r)
        stream = iter(calls)

        def consume(expected, j):
            pool, chosen, hits, scanned = next(stream)
            assert pool == expected and len(chosen) <= r
            groups[i, j].append((len(pool), hits, scanned))
            return chosen

        def replay(x, j):
            nonlocal peak
            if len(x) == 1:
                pool = [x.start]
            else:
                m = len(x)//2
                pool = replay(x[:m], j+1) + replay(x[m:], j+1)
            chosen = consume(pool, j)
            peak = max(peak, len(chosen))
            return chosen

        consume(replay(s, 0), h+1)
        assert next(stream, None) is None

    def visit(x, i):
        if len(x) >= 2:
            l, r = x[:len(x)//2], x[len(x)//2:]
            factor(l, r, i)
            factor(r, l, i)
            visit(l, i+1)
            visit(r, i+1)

    with patch.object(pivot, 'batch', batch), patch.object(pivot, 'sort', sort):
        visit(range(n), 0)
    assert peak <= rational and all(i < h and j < h+2 for i, j in groups)
    counts.update(cases=1, levels=len(groups))
    return rows, table, peak, groups


def emit():
    print('''import MathProofs.DyadicRank.StoredFastLoopCost
open DyadicRank.StoredBit.FastLoop

abbrev Reply := Nat × Nat × List Nat × List Nat × List Nat

def inspectGrid (rows : List (List Nat)) (table : List Reply) : IO Unit := do
  let n := rows.length
  let N : Rows := fun i => rows[i]?.getD []
  let pick : Pick := fun t xs keys =>
    let reply := table.find? fun (lo, hi, pool, hits, _) =>
      t.1 == lo && t.2 == hi && xs == pool && keys == hits
    -- A missing selection forces the reported peak above the graph order.
    (reply.map fun (_, _, _, _, kept) => kept).getD (List.range (n+1))
  let g := generate n N pick
  IO.println s!"P {g.peak}"
  for i in List.range (Nat.clog 2 n + 2) do
    for j in List.range (Nat.clog 2 n + 2) do
      let u := g.data i j
      IO.println s!"L {i} {j} {u.seen} {support u} {localFee u}"
      for (a,m) in u.sizes do IO.println s!"B {a} {m}"

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
''')
    for case in cases():
        rows, table, _, _ = measure(*case, Counter())
        replies = [(l, h, list(xs), list(keys), kept) for (l, h, xs, keys), kept in table.items()]
        print(f'#eval inspectGrid {rows} {replies}')


def verify(path):
    lines, counts = iter(path.read_text().splitlines()), Counter()
    for n, q, pairs in cases():
        _, _, peak, groups = measure(n, q, pairs, counts)
        assert next(lines) == f'P {peak}'
        height = max(0, n-1).bit_length()+2
        for i in range(height):
            for j in range(height):
                batches = groups[i, j]
                seen = sum(z for _, _, z in batches)
                support = sum(3*a+z+m for a, m, z in batches)
                fee = support + sum(4*m*max(0, m-1).bit_length()+5*m+10*a
                                    + 4*a*a+5*a*m+4*a**3 for a, m, _ in batches)
                got = next(lines)
                assert got == f'L {i} {j} {seen} {support} {fee}', (n, q, i, j, got)
                for a, m, _ in batches:
                    assert next(lines) == f'B {a} {m}'
    assert next(lines, None) is None and counts['rank_drops'] and counts['empty']
    print('bit_grid', dict(sorted(counts.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--emit', action='store_true')
    mode.add_argument('--verify', type=Path)
    args = parser.parse_args()
    if args.emit:
        emit()
    else:
        verify(args.verify)
