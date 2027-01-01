"""Build the doubled file, prepare it once and factor both sides of every split.

Run with python3 -B for the reference checks. Use --emit to generate a Lean
program and --verify FILE to check its stdout, including scratch and guards.
Only the original rows and permutation are loaded into the initial bank.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_cut_bank_order import cuts, stream
from check_cut_bank_pool import factor
from check_cut_bank_raw import compact
from check_cut_pivot import depth, rank


def cases():
    # Exact identifier and enlarged header limits. No directory is needed here.
    yield [[]], [0], 0, 1, None
    yield [[1, 1], []], [1, 0], 1, 2, None
    yield [[], [0, 0]], [1, 0], 0, 2, None
    for n in range(1, 6):
        order = list(range(1, n, 2))+list(reversed(range(0, n, 2)))
        for a in range(n):
            rows = []
            for x in range(n):
                block = [y for y in reversed(range(n)) if x != y and (x+y+a) % 3]
                rows.append(block+block[::2]+block[::-1])
            yield rows, order, a, None, (2, 3, 5)[(n+a) % 3]
    # The old sibling panels J-I have a rank drop modulo q in both directions.
    for q in (2, 3):
        k = q+1
        rows = [[j for j in range(2*k) if i % k != j % k] for i in range(2*k)]
        yield rows, list(reversed(range(2*k))), k, None, q
    yield [[] for _ in range(7)], [6, 2, 0, 3, 4, 5, 1], 1, None, 5


def layouts():
    for rows, order, a, w, q in cases():
        n = len(rows)
        e = sum(map(len, rows))
        m, v = 2*n, e+2*n
        perm = n+e
        file = perm+n
        seq = file+m+v
        ids, first, tab, placed = [seq+k*m for k in range(1, 5)]
        idx = placed+m+v
        raw = idx+m
        src = raw+m+v
        directory = src+m+2*v
        dst = directory+m
        tmp = dst+m
        out = tmp+m+v
        base = 3
        if q is None:
            stop, calls = ids, []
        else:
            stop = out+3*v+3*m*m+4*m
            calls = list(cuts(0, m))
            w = max(m*m, q).bit_length()
            while base+w*directory > 1 << w:
                w += 1
        args = [n, a, w, base, perm, file, seq, ids, first, tab, placed, idx, raw,
                src, directory, dst, tmp, out, stop, q or 0, depth(m)]
        yield args, rows, order, calls


def emit():
    print('''import MathProofs.DyadicRank.StoredDoubleStart
import MathProofs.DyadicRank.StoredLabelCall
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def checkDouble (cases : List (String × List (Nat × Nat × Nat × Nat))) : IO Unit := do
  for (line, cuts) in cases do
    match (line.splitOn " ").map String.toNat! with
    | n :: a :: w :: base :: perm :: file :: seq :: ids :: first :: tab :: placed ::
        idx :: raw :: src :: dir :: dst :: tmp :: out :: stop :: q :: d :: input =>
      let p := fun i => base+w*i
      let dirty := Array.replicate (p stop+7) (Arena.narrow 1 (if q == 0 then 0 else 1))
      let b := input.zipIdx.foldl (fun z u =>
        store (p u.2) (Arena.narrow w u.1) z) dirty
      let t := Double.build n a base (p perm) (p file) (p seq) w b
      IO.println t.2
      IO.println (t.1.toList.map Fin.val)
      unless cuts.isEmpty do
        let u := Label.prepare (n+n) (p file) (p seq) (p ids) (p first)
          (p tab) (p placed) (p idx) w t.1
        IO.println u.2
        let mut bank := u.1
        IO.println (bank.toList.map Fin.val)
        for (i,x,lo,hi) in cuts do
          let z := Label.call q (n+n) d (p ids) (p idx) i x (p raw) (p src)
            (p dir) (p dst) (p tmp) (p out) w (lo,hi) bank
          IO.println s!"{z.1} {z.2.1} {z.2.2.1} {z.2.2.2.2}"
          bank := z.2.2.2.1
          IO.println (bank.toList.map Fin.val)
    | _ => throw (IO.userError "malformed double input")

#eval checkDouble [''')
    tests = []
    for args, rows, order, calls in layouts():
        data = ' '.join(map(str, args+stream(rows)+order))
        tests.append(f'  ("{data}", {calls})')
    print(',\n'.join(tests)+']')


def check(lines=None):
    stats = Counter()

    def compare(counts, bits):
        stats.update(images=1, final_bits=len(bits), total=counts[-1])
        if lines is not None:
            actual = list(map(int, next(lines).split()))
            assert actual == counts, (stats['images'], actual, counts)
            assert json.loads(next(lines)) == bits, stats['images']

    for args, rows, order, calls in layouts():
        (n, a, w, base, perm, file, seq, ids, first, tab, placed, idx, raw,
         src, directory, dst, tmp, out, stop, q, d) = args
        e = perm-n
        m, v = 2*n, e+2*n
        assert sorted(order) == list(range(n)) and 0 <= a < n
        assert m <= 1 << w and all(len(row)+1 < 1 << w for row in rows)
        data = stream(rows)+order
        # Zeros expose a missing maximal header. Ones expose unwritten empty rows.
        fill = int(bool(calls))
        bank = data+[fill*((1 << w)-1)]*(stop-file)

        def image():
            assert len(bank) == stop and bank[:file] == data
            assert all(0 <= z < 1 << w for z in bank)
            return [fill]*base+[z >> k & 1 for z in bank for k in range(w)]+[fill]*7

        extended = [[n+a]+row for row in rows]
        extended.extend(list(range(n)) if i == a else [] for i in range(n))
        bank[file:seq] = stream(extended)
        bank[seq:ids] = order+[n+y for y in order]
        # One read of the initial file and one write of the enlarged file.
        cost = w*(len(data)+len(stream(extended))+m)
        assert cost == w*(8*n+2*e)
        stats.update(builds=1, construction=cost, original_entries=e)
        compare([cost], image())
        if not calls:
            assert m == 1 << w and max(map(len, extended)) == (1 << w)-1
            continue

        # Compute the positioned lists directly from the original graph.
        inv = [order.index(i) for i in range(n)]
        targets = [[n+inv[a]]+[inv[y] for y in rows[x]] for x in order]
        targets.extend(inv if x == a else [] for x in order)
        bank[ids:first] = range(m)
        bank[tab:placed] = inv+[n+i for i in inv]
        bank[placed:idx] = stream(targets)
        for i in range(m):
            bank[first+i] = base+w*(file+len(stream(extended[:i])))
            bank[idx+i] = base+w*(placed+len(stream(targets[:i])))
        cost = w*(15*m+5*v)
        stats.update(prepared=1, preparation=cost)
        compare([cost], image())
        prefix = bank[:raw]
        # Two cross cuts, the old subtree and the edgeless copy subtree.
        old = [rank([rows[x] for x in order[i:i+xlen]], order[lo:hi])
               for i, xlen, lo, hi in cuts(0, n)]
        probes = 0
        for (i, size, lo, hi), r in zip(calls, [1, 1]+old+[0]*len(old), strict=True):
            names = list(range(i, i+size))
            part = stream(targets[i:i+size])
            bank[raw:raw+len(part)] = part
            work = bank[raw:directory]
            blocks, front = compact(work, w, len(part), src-raw, directory-raw, stats)
            bank[raw:directory] = work
            counts, bits = factor(q, m, d, w, base, names, blocks, stats,
                                  bank, src, directory, dst, tmp, out, (lo, hi))
            copy = w*(3*size+2*len(part))
            counts[-1] += copy+front
            probes += counts[-1]
            stats.update(extraction=copy)
            assert bank[:raw] == prefix
            panel = targets[i:i+size]
            assert rank(panel, range(lo, hi)) == r
            assert counts[0] == rank(panel, range(lo, hi), q)
            compare(counts, bits)
        peak = max([1]+old)
        assert probes <= 225*w*(peak*v+(m+1)*peak**2)*(2+(m+v+1).bit_length())**3
    if lines is not None:
        assert next(lines, None) is None
    print('double comparison' if lines is not None else 'double Python', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', action='store_true')
    mode.add_argument('--verify', type=Path)
    args = parser.parse_args()
    if args.emit:
        emit()
    elif args.verify:
        with args.verify.open() as lines:
            check(lines)
    else:
        check()
