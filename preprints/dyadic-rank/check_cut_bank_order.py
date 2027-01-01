"""Start with a raw host and a permutation. Reuse one bank across all cuts.

Run with no arguments for Python checks, or use --emit then --verify FILE
to compare to Lean. The first line for each host checks preprocessing.
Subsequent pairs of lines check one directed call and all bank bits.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_cut_bank_pool import factor
from check_cut_bank_raw import compact
from check_cut_pivot import depth, rank


def cuts(i, n):
    if n > 1:
        k = n//2
        yield i, k, i+k, i+n
        yield i+k, n-k, i, i+k
        yield from cuts(i, k)
        yield from cuts(i+k, n-k)


def examples():
    yield [], [], 2
    for n in (1, 3, 4, 5, 7):
        order = list(range(n))[1::2]+list(range(n))[::2][::-1]
        for q in (2, 3, 5):
            rows = [[j for j in reversed(range(n))
                     for _ in range((i*i+j+2*i*j+q) % 4)] for i in range(n)]
            yield rows, order, q
            a = order[n//2]
            extra = [list(range(n)) if i == a else [] for i in range(n)]
            yield [[n+a]+r for r in rows]+extra, order+[n+i for i in order], q


def stream(rows):
    return [v for row in rows for v in [len(row)]+row]


def layouts():
    for rows, order, q in examples():
        n = len(rows)
        e = sum(map(len, rows))
        perm = n+e
        ids, first, table, placed = [perm+k*n for k in range(1, 5)]
        idx = placed+perm
        raw = idx+n
        src = raw+perm
        directory = src+n+2*e
        dst = directory+n
        tmp = dst+n
        out = tmp+perm
        stop = out+3*e+3*n*n+4*n
        base = 3
        w = max(4, (n*n).bit_length())
        while base+w*directory > 1 << w:
            w += 1
        args = [q, n, depth(n), w, base, perm, ids, first, table, placed, idx,
                raw, src, directory, dst, tmp, out, stop]
        yield args, rows, order


def emit():
    print('''import MathProofs.DyadicRank.StoredLabelCall
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def checkOrder (cases : List (String × List (Nat × Nat × Nat × Nat))) : IO Unit := do
  for (line, cuts) in cases do
    match (line.splitOn " ").map String.toNat! with
    | q :: n :: d :: w :: base :: perm :: ids :: first :: tab :: placed :: idx ::
        raw :: src :: dir :: dst :: tmp :: out :: stop :: input =>
      let p := fun i => base+w*i
      let dirty := Array.replicate (p stop+7) (Arena.narrow 1 1)
      let b := input.zipIdx.foldl (fun z u =>
        store (p u.2) (Arena.narrow w u.1) z) dirty
      let u := Label.prepare n base (p perm) (p ids) (p first) (p tab) (p placed) (p idx) w b
      IO.println u.2
      let mut bank := u.1
      IO.println (bank.toList.map Fin.val)
      for (i,a,lo,hi) in cuts do
        let z := Label.call q n d (p ids) (p idx) i a (p raw) (p src) (p dir)
          (p dst) (p tmp) (p out) w (lo,hi) bank
        IO.println s!"{z.1} {z.2.1} {z.2.2.1} {z.2.2.2.2}"
        bank := z.2.2.2.1
        IO.println (bank.toList.map Fin.val)
    | _ => throw (IO.userError "malformed host")

#eval checkOrder [''')
    tests = []
    for args, rows, order in layouts():
        data = ' '.join(map(str, args+stream(rows)+order))
        tests.append(f'  ("{data}", {list(cuts(0, len(rows)))})')
    print(',\n'.join(tests)+']')


def check(lines=None):
    stats = Counter()

    def compare(counts, bits):
        stats.update(images=1, final_bits=len(bits), total=counts[-1])
        if lines is not None:
            actual = list(map(int, next(lines).split()))
            assert actual == counts, (stats['images'], actual, counts)
            assert json.loads(next(lines)) == bits, stats['images']

    for args, rows, order in layouts():
        (q, n, d, w, base, perm, ids, first, table, placed, idx, raw,
         src, directory, dst, tmp, out, stop) = args
        assert sorted(order) == list(range(n))
        e = perm-n
        data = stream(rows)+order
        bank = data+[(1 << w)-1]*(stop-ids)
        bank[ids:first] = range(n)
        bank[table:placed] = [order.index(x) for x in range(n)]
        targets = [[order.index(y) for y in rows[x]] for x in order]
        bank[placed:idx] = stream(targets)
        for i in range(n):
            bank[first+i] = base+w*len(stream(rows[:i]))
            bank[idx+i] = base+w*(placed+len(stream(targets[:i])))
        assert all(0 <= z < 1 << w for z in bank) and len(bank) == stop
        cost = w*(15*n+5*e)
        stats.update(hosts=1, preparation=cost)
        compare([cost], [1]*base+[x >> k & 1 for x in bank for k in range(w)]+[1]*7)
        prefix = bank[:raw]
        rational = 1
        probes = 0
        for i, a, lo, hi in cuts(0, n):
            names = list(range(i, i+a))
            part = stream(targets[i:i+a])
            m = len(part)
            bank[raw:raw+m] = part
            work = bank[raw:directory]
            blocks, front = compact(work, w, m, src-raw, directory-raw, stats)
            bank[raw:directory] = work
            counts, bits = factor(q, n, d, w, base, names, blocks, stats,
                                  bank, src, directory, dst, tmp, out, (lo, hi))
            copy = w*(3*a+2*m)
            counts[-1] += copy+front
            probes += counts[-1]
            stats.update(extraction=copy)
            assert bank[:raw] == prefix and bank[:ids] == data
            original = [[j for j in range(lo, hi) if order[j] in rows[order[x]]] for x in names]
            rational = max(rational, rank(original, range(n)))
            assert counts[0] == rank(original, range(n), q)
            chosen = bank[dst:dst+counts[0]]
            assert len(set(chosen)) == len(chosen) and set(chosen) <= set(names)
            start = out+counts[1]+counts[2]+2*len(chosen)**2+4*len(chosen)
            for k, row in enumerate(original):
                coeff = bank[start+k*len(chosen):start+(k+1)*len(chosen)]
                for j in range(n):
                    assert sum(c for c, x in zip(coeff, chosen)
                               if j in original[x-i]) % q == int(j in row)
            compare(counts, bits)
        scale = rational*e+(n+1)*rational**2
        assert probes <= 225*w*scale*(2+(n+e+1).bit_length())**3
    if lines is not None:
        assert next(lines, None) is None
    print('order comparison' if lines is not None else 'order Python', dict(sorted(stats.items())))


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
