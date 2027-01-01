"""Compare the Lean walk emitter with the actual packed record fields.

From this directory, after a serial build and with the objects in LEAN_PATH,
use a private scratch directory S. Run one Lean process under the build lock.

python3 -B check_cut_bit_agreement.py --emit > "$S/Inspect.lean"
lean -M24576 -j1 -DElab.async=false --trust=0 -DwarningAsError=true "$S/Inspect.lean" > "$S/records"
python3 -B check_cut_bit_agreement.py --verify "$S/records"
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

from check_cut_bank_acquire import encode
from check_cut_bit_packed import Trace
from check_cut_bit_rounds import partitions
from check_cut_bit_rows import Rows, reserve
from check_cut_bit_walk import issue


def cases():
    yield [], 3
    # Each loopless digraph on three vertices, including pure returns.
    for mask in product(range(2), repeat=6):
        bits = iter(mask)
        yield [[y for y in range(3) if y != x and next(bits)] for x in range(3)], 2
    rng = Random(182615)
    for p in range(1, 5):
        for n in (4, 5, 6):
            rows = []
            for x in range(n):
                adj = [y for y in range(n) if y != x]
                rows.append(rng.choices(adj, k=rng.randrange(1, 2*n)))
            yield rows, p


def emit():
    print('''import MathProofs.DyadicRank.StoredWalkTraffic
open DyadicRank.StoredWalk

def inspectWalk (n p : Nat) (rows ws : List (List Nat)) : IO Unit := do
  let N : Graph n := fun i => (rows[i.val]?.getD []).filterMap fun x =>
    if h : x < n then some ⟨x,h⟩ else none
  let t := compile p N ws
  IO.println s!"H {walks N} {need p N ws} {charge p N ws}"
  for e in t.entries do IO.println s!"D {e.2}"
  for g in t.code do IO.println s!"G {g.x} {g.y} {if g.mul then 1 else 0}"
''')
    for rows, p in cases():
        ws = list(map(list, partitions(p)))
        print(f'#eval inspectWalk {len(rows)} {p} {rows} {ws}')


def packed(raw, p, totals):
    n, q, width = len(raw), 5, 23
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    for x in range(n):
        pairs.insert(x*2, (n, x))
    size = (p+2)*n
    src = encode(n, 1, [1]*size, pairs)
    rows = Rows(n, p, 1, src, width)
    cap = rows.survey()
    ws = partitions(p)
    table = 3*n+2*rows.d+p+cap
    m = reserve(width, table+2*len(ws))
    t = Trace(q, width)
    t.leaf(0)
    t.leaf(1)
    for j in range(size):
        t.leaf(rows.weight(j))
    r0 = rows.mem.reads
    for k in reversed(range(len(ws))):
        issue(rows, t, m, table, k, ws[k], cap, totals)
    # Include the fresh zero and all accumulator records by their tariffs.
    visits = (rows.mem.reads-r0+m.reads+m.writes)//width+2*len(ws)
    fee = 9+4*size+25*(t.records+len(ws))+visits
    yield f'H {cap} {t.m.end+2+6*len(ws)} {fee}'
    for k in range(len(ws)):
        yield f'D {m[table+2*k]}'
    j = t.last
    for _ in range(t.records):
        prev, x, y, c = (t.m[j-i] for i in (4, 3, 2, 1))
        assert c in (1, q) and prev == (j-6 if j > 5+2*size+4 else 0)
        yield f'G {x} {y} {int(c == q)}'
        j = prev
    assert j == 0
    totals.update(cases=1, gates=t.records)


def verify(path):
    lines = iter(path.read_text().splitlines())
    totals = Counter()
    for j, (rows, p) in enumerate(cases()):
        for k, expect in enumerate(packed(rows, p, totals)):
            got = next(lines, None)
            assert got == expect, (j, k, expect, got)
    assert next(lines, None) is None
    print('agreement', dict(totals))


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
