"""Compare executable Lean selection with exact elimination on binary panels.

Run --emit, check the generated Lean file under the serial build lock
against StoredFastLoopPeak and StoredFastLoopTransfers and give plain output to --verify.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from unittest.mock import patch

import check_cut_uniform_pivot as packed
from check_cut_pivot import rank


def emit():
    print('''import MathProofs.DyadicRank.StoredFastLoopPeak
import MathProofs.DyadicRank.StoredFastLoopTransfers
open DyadicRank.StoredBit.FastLoop
open DyadicRank.StoredBit.FastLoop.Pivot.Access

def addr : Site → Nat
  | .key k => 1+k
  | .pool k => 101+k
  | .mat k => 201+k
  | .sampleCell k => 301+k
  | .idSlot k => 401+k
  | .record k => 501+k

def encodeAction : Action → Int
  | .rd s => addr s
  | .wr s => -(addr s : Int)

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
        let v := Pivot.batch q N t xs
        let w := Pivot.batch q N t u.chosen
        let tape := w.tape.map fun e => e.target :: e.norm.toList
        IO.println s!"{a} {code} {q} {u.peak} {z.kept} {u.chosen}"
        IO.println s!"{v.result.kept} {v.result.tests} {z.tests}"
        IO.println tape
        IO.println ((traffic q N t xs).map encodeAction)

#eval checkPanels
''')


class Watch(packed.Heap):
    """Start observing after reservation of the record array."""

    def __init__(self):
        super().__init__()
        self.regions = []
        self.actions = []
        self.after_sort = False

    def remember(self, base, size):
        assert size < 100
        self.regions.append(range(base, base+size))
        return base

    def reserve(self, size, fill=0):
        base = super().reserve(size, fill)
        return self.remember(base, size) if self.after_sort else base

    def locate(self, i):
        for k, region in enumerate(self.regions):
            if i in region:
                return 100*k + 1 + i-region.start
        raise AssertionError(i)

    def __getitem__(self, i):
        if len(self.regions) == 6:
            self.actions.append(self.locate(i))
        return super().__getitem__(i)

    def __setitem__(self, i, v):
        if len(self.regions) == 6:
            self.actions.append(-self.locate(i))
        super().__setitem__(i, v)


def trace(a, rows, q, keep):
    m = Watch()
    pool = m.reserve(a)
    for i, x in enumerate(reversed(rows)):
        m[pool+i] = x
    # Supply the same out-of-range misses as the Lean test.
    m.m = m
    m.row = lambda x: [a+1, 0] + [j+1 for j in reversed(rows[x])]
    sort = packed.sort

    def sorted_keys(heap, base, size):
        keys = sort(heap, base, size)
        m.remember(keys, size)
        m.remember(pool, a)
        m.after_sort = True
        return keys

    with patch.object(packed, 'sort', sorted_keys):
        ids, k, _ = packed.batch(m, pool, a, range(1, a+1), q, Counter())
    assert list(m.a[ids:ids+k]) == keep
    return m.actions


def replay(rows, basis, tape, q):
    assert len(basis) == len(tape)
    for row in rows.values():
        coeff = [0]*len(basis)

        def value(j):
            return sum(c for i, c in zip(basis, coeff, strict=True) if j in rows[i]) % q

        for col, *normal in tape:
            assert 1 <= col <= len(rows) and all(0 <= x < q for x in normal)
            delta = (col-1 in row)-value(col-1)
            coeff = [(c+delta*u) % q for c, u in zip(coeff, normal, strict=True)]
        assert all(value(j) == (j in row) for j in range(len(rows)))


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
                result, tests = next(lines).rsplit(']', 1)
                assert json.loads(result+']') == one
                x, y = map(int, tests.split())
                assert x == y
                tape = json.loads(next(lines))
                replay(rows, merged, tape, q)
                got = json.loads(next(lines))
                assert got == trace(a, rows, q, one), (a, code, q)
                count.update(actions=len(got), writes=sum(x < 0 for x in got),
                             cells=a*a, records=len(tape), probes=x)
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
