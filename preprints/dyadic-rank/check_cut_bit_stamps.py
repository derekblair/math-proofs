"""Compare Lean's vector and array passes and modular sources with two oracles.

With the StoredWalkSurvey, StoredWalkIngest and StoredWalkSource objects on
LEAN_PATH, use a private S and hold the serial build lock for the middle step.
python3 -B check_cut_bit_stamps.py --emit > "$S/Inspect.lean"
lean -M24576 -j1 -DElab.async=false --trust=0 -DwarningAsError=true "$S/Inspect.lean" > "$S/stamps"
python3 -B check_cut_bit_stamps.py --verify "$S/stamps"
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path

from check_cut_bank_acquire import encode
from check_cut_bit_compiler import masses
from check_cut_bit_rounds import partitions
from check_cut_bit_rows import Rows


def cases():
    yield 0, 1, []
    yield 1, 3, [(1, 0)]
    for mask in product(range(2), repeat=6):
        bits = iter(mask)
        rows = [[y for y in range(3) if y != x and next(bits)] for x in range(3)]
        # Repeat targets across other insertions, interleave reversed order markers.
        seq = [(x, y) for x, row in enumerate(rows) for y in row + row[:1]]
        for i in range(3):
            seq.insert(2*i, (3, 2-i))
        yield 3, 2, seq
    for n, p in [(4, 2), (5, 3), (6, 4)]:
        seq = [(0, j) for j in range(2, n)] + [(0, 2)]
        seq += [(j, 1) for j in reversed(range(2, n))] + [(2, 1)]
        for j in range(n):
            seq.insert(j*2, (n, j))
        yield n, p, seq


def weights(n, p):
    return [(-1)**(j//n)*(1+j % 2) if j != n+2 else 0 for j in range(n*(p+2))]


def emit():
    print('''import MathProofs.DyadicRank.StoredWalkSurvey
import MathProofs.DyadicRank.StoredWalkIngest
import MathProofs.DyadicRank.StoredWalkSource
open DyadicRank.StoredWalk

def inspectRows (n p : Nat) (pairs : List (Nat × Nat)) (ws : List (List Nat))
    (weights : List Int) : IO Unit := do
  let heads := pairs.foldl (fun v a => File.put v a.1 a.2) (File.empty n)
  let s := File.squeeze heads
  let info := Stamp.measure s
  IO.println s!"C {s.reads} {s.writes} {info.1} {info.2}"
  for j in s.starts do IO.println s!"B {j}"
  for x in s.data do IO.println s!"V {x.val}"
  let t := compile p (Stamp.recover s) ws
  let w : Site p n → Int := fun i => weights[i.1.val*n+i.2.val]?.getD 0
  for a in ws do
    let k := source t a
    for q in [2, 3, 5, 9] do
      for r in List.finRange (p+2) do
        for x in List.finRange n do
          let v := load (Jet.mark w (r,x))
          let z := read (modular q) (fun j => reduce q (v j)) (base p n) t.code k
          IO.println s!"M {z.2}"
''')
    for n, p, seq in cases():
        ws = list(map(list, partitions(p)))
        print(f'#eval inspectRows {n} {p} {seq} {ws} {weights(n,p)}')


def expected(n, p, seq, counts):
    w = weights(n, p)
    rows = Rows(n, p, 2, encode(n, 2, w, seq), 17)
    count = rows.survey()
    yield f'C {n+3*rows.e} {2*n+1+2*rows.d} {count} {3*rows.d}'
    for j in range(n+1):
        yield f'B {rows.mem[rows.base+j]}'
    for j in range(rows.d):
        yield f'V {rows.mem[rows.dst+j]}'
    raw = [[y for k, y in seq if k == x] for x in range(n)]
    for replies in masses(raw, p, w, partitions(p)).values():
        for q in (2, 3, 5, 9):
            for a in replies[1:]:
                yield f'M {a % q}'
                counts.update(marks=1, negative=int(a < 0), nonzero=int(a % q != 0))
    counts.update(files=1, starts=n+1, targets=rows.d, duplicates=rows.e-rows.d, walks=count)


def verify(path):
    lines = iter(path.read_text().splitlines())
    counts = Counter()
    for i, case in enumerate(cases()):
        for j, want in enumerate(expected(*case, counts)):
            got = next(lines, None)
            assert got == want, (i, j, want, got)
    assert next(lines, None) is None
    assert counts['negative'] and counts['nonzero'] and counts['duplicates']
    print(dict(counts))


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
