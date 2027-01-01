"""Compare the Lean thin-array decoder against the archive product oracle.

Use python3 -B with --emit for the Lean driver or --verify FILE for its
stdout. Lean receives only the permutation and the used packet words.
The decoder starts with dirty scratch and a nonzero initial bit offset.
"""
import argparse
import io
import json
from collections import Counter
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import check_cut_bank_archive as archive


def instances():
    result = []
    readback = archive.readback

    def keep(words, q, rows, order, stats, w, start):
        result.append((w, order, words))
        return readback(words, q, rows, order, stats, w, start)

    with patch.object(archive, 'readback', keep), redirect_stdout(io.StringIO()):
        archive.check()
    return result


def emit():
    print('''import MathProofs.DyadicRank.StoredRetainedCache
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained

def fields (a : Block) := a.rank :: (a.coeff.toList ++ a.mask.toList)

def traceTree : Tree → List Nat
  | .tip => []
  | .fork a b l r => fields a ++ fields b ++ traceTree l ++ traceTree r

def checkDecoder (lines : List String) : IO Unit := do
  for line in lines do
    match (line.splitOn " ").map String.toNat! with
    | m :: w :: data =>
      let p : Archive.Plan := ⟨m,0,w,3+w*m⟩
      let b := Array.replicate (p.top+w*(data.length-m)+7) (Arena.narrow 1 1)
      let b := (data.take m).zipIdx.foldl (fun z u =>
        store (3+w*u.2) (Arena.narrow w u.1) z) b
      let b := (data.drop m).zipIdx.foldl (fun z u =>
        store (p.top+w*u.2) (Arena.narrow w u.1) z) b
      let t := cache p 3 b
      IO.println ([t.image.next,t.probes,t.image.probes,t.image.tree.words] ++
        t.inverse.toList ++ traceTree t.image.tree)
    | _ => throw (IO.userError "bad decoder input")

#eval checkDecoder [''')
    print(',\n'.join('  "'+' '.join(map(str, [len(order), w]+order+words))+'"'
                     for w, order, words in instances())+']')


def expected(w, order, words, stats):
    m, cursor, probes, length, trace = len(order), 0, 0, 0, []
    for _, size, lo, hi in archive.cuts(0, m):
        d, k = words[cursor:cursor+2]
        cursor += 2
        keys = words[cursor:cursor+k]
        cursor += k
        coeff = words[cursor:cursor+size*d]
        cursor += size*d
        support = set(keys)
        mask = [int(j in support) for j in range(lo*d, hi*d)]
        assert sum(mask) == k
        probes += w*(2+size*d+sum(archive.comparisons(keys, j, stats)
                                  for j in range(lo*d, hi*d)))
        trace.extend([d]+coeff+mask)
        length += len(coeff)+len(mask)
        stats.update(packets=1, zero=d == 0, coefficients=len(coeff), mask=len(mask))
    assert cursor == len(words)
    assert probes <= 4*w*max(0, m-1)+length*w*(w+1)
    stats.update(images=1, probes=probes, inverse_probes=3*w*m, inverse=m)
    stop = 3+w*(15*m+3*m*m+cursor)
    return [stop, probes+3*w*m, probes, length]+[order.index(i) for i in range(m)]+trace


def check(lines=None):
    stats = Counter()
    for w, order, words in instances():
        want = expected(w, order, words, stats)
        if lines is not None:
            assert json.loads(next(lines)) == want, stats['images']
    if lines is not None:
        assert next(lines, None) is None
    assert all(stats[k] for k in ('zero', 'hits', 'misses'))
    print('decode comparison' if lines is not None else 'decode Python', dict(sorted(stats.items())))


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
