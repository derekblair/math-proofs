"""Save every sibling factorization, then recover all products from the final file.

Run with python3 -B for Python checks. Use --emit for the Lean driver and
--verify FILE for its plain stdout. Lean receives no list of cuts or packets.
Each host is prepared once. The next prime inherits all bank bits.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_cut_bank_double import cases
from check_cut_bank_order import cuts, stream
from check_cut_bank_factor import comparisons
from check_cut_bank_pool import factor
from check_cut_bank_raw import compact
from check_cut_pivot import depth, rank


PRIMES = [5, 3, 2]


def hosts():
    yield [], [], 0
    # Both packets fill the entire reserve on this two-vertex input.
    yield [[1], [0]], [1, 0], 2
    for a in (5, 2):
        yield [[3, 3, 1, 2, 1], [], [4, 4], [0], [2, 1, 2]], [4, 2, 0, 3, 1], a
    for rows, order, a, _, q in cases():
        if q is not None:
            yield rows, order, len(rows)
            yield rows, order, a


def layouts():
    for rows, order, a in hosts():
        n, e = len(rows), sum(map(len, rows))
        assert sorted(order) == list(range(n)) and 0 <= a <= n
        # Use a = n for an unmodified host. Always size from the old cut ranks.
        r = max([1]+[rank([rows[x] for x in order[i:i+s]], order[lo:hi])
                     for i, s, lo, hi in cuts(0, n)])
        m, v = (2*n, e+2*n) if a < n else (n, e)
        ids = (2*n+e if a < n else 0)+2*m+v
        directory = ids+7*m+4*v
        top = ids+14*m+8*v+3*m*m
        capacity = depth(m)*((2+r)*m+v)
        base = 3
        w = max(m*m, v, max(PRIMES)).bit_length()
        while base+w*directory > 1 << w:
            w += 1
        yield [n, a, base, w, n+e, v, top+capacity], rows, order, r


def emit():
    print('''import MathProofs.DyadicRank.StoredArchivePrice
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def checkArchive (lines : List String) : IO Unit := do
  for line in lines do
    match (line.splitOn " ").map String.toNat! with
    | n :: a :: base :: w :: perm :: v :: stop :: input =>
      let pos := fun i => base+w*i
      let m := if a < n then n+n else n
      let file := if a < n then perm+n else 0
      let seq := file+m+v
      let p : Archive.Plan := ⟨m,v,w,pos (seq+m)⟩
      let dirty := Array.replicate (pos stop+7) (Arena.narrow 1 1)
      let b := input.zipIdx.foldl (fun z u =>
        store (pos u.2) (Arena.narrow w u.1) z) dirty
      let t := if a < n then Double.build n a base (pos perm) (pos file) (pos seq) w b
               else (b,0)
      let u := Label.prepare m (pos file) (pos seq) p.ids p.first p.tab p.placed p.idx w t.1
      IO.println s!"{t.2} {u.2} {p.top}"
      let mut bank := u.1
      IO.println (bank.toList.map Fin.val)
      for q in '''+str(PRIMES)+''' do
        let z := Archive.all p q bank
        IO.println s!"{q} {z.count} {z.probes}"
        bank := z.bank
        IO.println (bank.toList.map Fin.val)
        let zscan := Archive.scan w bank p.jobs p.top
        let mut reads := #[zscan.1,zscan.2]
        let mut s := p.top
        for j in p.jobs do
          for i in [:j.size] do
            for y in [:p.n] do
              let ans := Archive.query q s w j.size i y bank
              reads := (reads.push ans.1).push ans.2
          s := (Archive.header s w j.size bank).next
        IO.println reads.toList
    | _ => throw (IO.userError "malformed archive input")

#eval checkArchive [''')
    print(',\n'.join('  "'+' '.join(map(str, args+stream(rows)+order))+'"'
                     for args, rows, order, _ in layouts())+']')


def readback(words, q, rows, order, stats, w, start):
    """Use only the permanent output, input graph and order. Scratch is unavailable."""
    m, cursor = len(rows), 0
    reads = [start+w*len(words), 4*w*max(0, m-1)]
    stats.update(scan_probes=reads[1])
    searches = Counter()
    for i, size, lo, hi in cuts(0, m):
        d, k = words[cursor:cursor+2]
        cursor += 2
        keys = words[cursor:cursor+k]
        cursor += k
        assert len(keys) == k and keys == sorted(set(keys))
        assert all(lo*d <= key < hi*d for key in keys)
        basis = [set() for _ in range(d)]
        for key in keys:
            col, row = divmod(key, d)
            basis[row].add(col)
        panel = [{j for j in range(lo, hi) if order[j] in rows[order[x]]}
                 for x in range(i, i+size)]
        assert all(b in panel for b in basis)
        assert rank(panel, range(m), q) == d == rank(basis, range(m), q)
        for row in panel:
            c = words[cursor:cursor+d]
            cursor += d
            assert len(c) == d and all(0 <= z < q for z in c)
            for j in range(m):
                assert sum(z for z, b in zip(c, basis) if j in b) % q == int(j in row)
                lookups = sum(comparisons(keys, j*d+t, searches) for t in range(d))
                probes = w*(2+d+lookups)
                assert probes <= w*(2+d*(1+max(1, k.bit_length())))
                reads.extend((int(j in row), probes))
                stats.update(query_probes=probes)
        stats.update(packets=1, keys=k, products=size*m, coefficients_read=size*d)
    assert cursor == len(words)
    return reads


def check(lines=None):
    stats = Counter()
    for args, original, order, r in layouts():
        n, a, base, w, perm, v, stop = args
        data = stream(original)+order
        bank = data+[(1 << w)-1]*(stop-len(data))
        rows, file, build = original, 0, 0
        if a < n:
            rows = [[n+a]+row for row in original]
            rows.extend(list(range(n)) if i == a else [] for i in range(n))
            order = order+[n+y for y in order]
            file = len(data)
            build = w*(8*n+2*(perm-n))
        m, h = len(rows), depth(len(rows))
        seq = file+m+v
        ids, first, tab, placed = [seq+k*m for k in range(1, 5)]
        idx = placed+m+v
        raw = idx+m
        src = raw+m+v
        directory = src+m+2*v
        dst = directory+m
        tmp = dst+m
        out = tmp+m+v
        top = out+3*v+3*m*m+4*m
        capacity = h*((2+r)*m+v)
        assert base+w*directory <= 1 << w and top+capacity == stop
        assert sum(map(len, rows)) == v and max(m, v) < 1 << w
        assert max(m*m, max(PRIMES)) <= 1 << w
        bank[file:ids] = stream(rows)+order
        bank[ids:first] = range(m)
        bank[tab:placed] = [order.index(i) for i in range(m)]
        targets = [[order.index(y) for y in rows[x]] for x in order]
        bank[placed:idx] = stream(targets)
        for i in range(m):
            bank[first+i] = base+w*(file+len(stream(rows[:i])))
            bank[idx+i] = base+w*(placed+len(stream(targets[:i])))
        prefix = bank[:raw]
        setup = w*(15*m+5*v)
        stats.update(hosts=1, doubled=a < n, construction=build, preparation=setup, total=build+setup)

        def compare(counts):
            assert bank[:raw] == prefix and bank[:len(data)] == data
            assert len(bank) == stop and all(0 <= x < 1 << w for x in bank)
            bits = [1]*base+[x >> k & 1 for x in bank for k in range(w)]+[1]*7
            stats.update(images=1, final_bits=len(bits))
            if lines is not None:
                actual = list(map(int, next(lines).split()))
                assert actual == counts, (stats['images'], actual, counts)
                assert json.loads(next(lines)) == bits, stats['images']

        compare([build, setup, base+w*top])
        previous = 0
        for q in PRIMES:
            before = bank[top:]
            cursor, probes, saved = top, 0, 0
            for i, size, lo, hi in cuts(0, m):
                part = stream(targets[i:i+size])
                bank[raw:raw+len(part)] = part
                work = bank[raw:directory]
                blocks, front = compact(work, w, len(part), src-raw, directory-raw, stats)
                bank[raw:directory] = work
                counts, _ = factor(q, m, h, w, base, list(range(i, i+size)), blocks, stats,
                                   bank, src, directory, dst, tmp, out, (lo, hi))
                d, hits, k, cost = counts
                start = out+hits
                left = start+k+2*d*d+4*d
                assert d <= r and k <= len(part)-size and left+size*d <= top
                packet = [d, k]+bank[start:start+k]+bank[left:left+size*d]
                assert cursor+len(packet) <= stop
                bank[cursor:cursor+len(packet)] = packet
                cursor += len(packet)
                copy = w*(3*size+2*len(part))
                saved += w*(2+2*(k+size*d))
                probes += copy+front+cost
                stats.update(extraction=copy)
            count = cursor-top
            assert count <= capacity and bank[cursor:] == before[count:]
            assert saved == 2*w*(count-2*max(m-1, 0)) <= 2*w*capacity
            assert probes <= 225*w*(r*v+(m+1)*r*r)*(2+(m+v+1).bit_length())**3
            compare([q, count, probes+saved])
            reads = readback(bank[top:cursor], q, rows, order, stats, w, base+w*top)
            if lines is not None:
                assert json.loads(next(lines)) == reads, (stats['images'], q)
            stats.update(sweeps=1, words=count, capacity=capacity, save=saved,
                         full=0 < count == capacity, shorter=count < previous, total=probes+saved)
            previous = count
    assert stats['packets'] == stats['runs'] and stats['coefficients_read'] == stats['coefficients']
    assert stats['full'] and stats['shorter'] and stats['drops']
    if lines is not None:
        assert next(lines, None) is None
    print('archive comparison' if lines is not None else 'archive Python', dict(sorted(stats.items())))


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
