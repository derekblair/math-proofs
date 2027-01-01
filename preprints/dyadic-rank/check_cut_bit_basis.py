"""Compare executable Lean selection with exact elimination on binary panels.

Run --emit, check the generated Lean file under the serial build lock
against StoredFastLoopPeak and give plain output to --verify.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_cut_pivot import rank


def emit():
    print('''import MathProofs.DyadicRank.StoredFastLoopPeak
open DyadicRank.StoredBit.FastLoop

def checkPanels : IO Unit := do
  for a in List.range 5 do
    let m := if a = 4 then 1 else 2^(a*a)
    for code in List.range m do
      let xs := (List.range a).reverse.map fun i => 2*i+1
      let t := (1,a+1)
      let N : Rows := fun x =>
        let hit := fun j => if a = 4 then decide (j ≠ x/2)
          else (code >>> (x/2*a+j)) % 2 == 1
        [a+1,0] ++ (((List.range a).filter hit).reverse.map (·+1))
      for q in [2,3,5] do
        let z := Pivot.decidePool q xs (inspect N t a xs 0).keys
        let u := merge N (Pivot.pick q) t 4 xs
        IO.println s!"{a} {code} {q} {u.peak} {z.kept} {u.chosen}"

#eval checkPanels
''')


def verify(path):
    count = Counter()
    lines = iter(path.read_text().splitlines())
    for a in range(5):
        for code in range(1 if a == 4 else 1 << (a*a)):
            cols = range(a)
            rows = {2*i+1: [j for j in cols if (j != i if a == 4 else code >> (i*a+j) & 1)]
                    for i in cols}
            rational = rank(list(rows.values()), cols)
            count['panels'] += 1
            for q in (2, 3, 5):
                r = rank(list(rows.values()), cols, q)
                assert r <= rational
                line = next(lines)
                head = f'{a} {code} {q} {r} '
                assert line.startswith(head), line
                one, rest = json.JSONDecoder().raw_decode(line[len(head):])
                merged = json.loads(line[len(head)+rest:])
                for xs in (one, merged):
                    assert len(xs) == len(set(xs)) == r
                    assert rank([rows[x] for x in xs], cols, q) == r
                count.update(pairs=1, chosen=2*r, drops=r < rational, zero=r == 0,
                             reordered=one != merged)
    assert next(lines, None) is None
    assert count['drops'] and count['reordered']
    print('basis', dict(sorted(count.items())))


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
