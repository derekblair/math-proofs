"""Compare the sorted-pass Lean program with a dense Python reference.

Run --emit to generate a Lean test. Supply its plain stdout to --verify.
All leading, trailing and unused bits take part in the comparison.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_cut_pivot import scan


SHAPES = [(0, 3), (1, 0), (2, 3), (3, 2), (3, 3), (4, 4), (5, 7)]


def emit():
    print('''import MathProofs.DyadicRank.StoredPassResult
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def event (l : Frame) : Action → Int
  | .rd s => (start l s + 1 : Nat)
  | .wr s => -((start l s + 1 : Nat) : Int)

def sampleRun (a n code q : Nat) : IO Unit := do
  let keys := (List.range (n*a)).filter fun i =>
    if a == 4 then decide (i/a ≠ i%a)
    else if a == 5 then ((i+3)*(i+code+1))%11 < 5
    else (code >>> i)%2 == 1
  let xs := (List.range a).reverse.map fun i => 2*i+1
  let input := (keys.map (· + 2*a)) ++ xs
  let w := if a < 4 then 4 else 6
  let l : Frame := ⟨a,keys.length,1+code%(w-1),w⟩
  let dirty := Array.replicate (limit l+7) (Arena.narrow 1 1)
  let b := input.zipIdx.foldl (fun z u =>
    store (l.base+w*u.2) (Arena.narrow w u.1) z) dirty
  let r := Machine.run q l b
  IO.println s!"{a} {n} {code} {q} {r.val} {r.probes}"
  IO.println (r.bank.toList.map Fin.val)
  IO.println (r.log.map (event l))

def verifyPass : IO Unit := do
  let shapes : List (Nat × Nat) := SHAPES
  for (a,n) in shapes do
    for code in List.range (if a == 5 then 11 else if a == 4 then 1 else 2^(a*n)) do
      for q in [2,3,7] do
        sampleRun a n code q

#eval verifyPass'''.replace('SHAPES', str(SHAPES)))


def check(lines, a, n, code, q, stats):
    def hit(i, j):
        if a == 4:
            return j != i
        k = j*a+i
        if a == 5:
            return (k+3)*(k+code+1) % 11 < 5
        return code >> k & 1

    rows = [{j+2 for j in range(n) if hit(i, j)} for i in range(a)]
    steps, _ = scan(rows, q, stats)
    w = 4 if a < 4 else 6
    base = 1+code % (w-1)
    xs = [2*i+1 for i in reversed(range(a))]
    keys = sorted(j*a+i for i, row in enumerate(rows) for j in row)
    mat = len(keys)+a
    v = mat+a*a
    ids = v+a
    rec = ids+a
    words = keys+xs+[(1 << w)-1]*(2*a*a+3*a)
    log = []

    def read(i):
        log.append(1+base+w*i)
        return words[i]

    def write(i, x):
        log.append(-1-base-w*i)
        assert 0 <= x < 1 << w
        words[i] = x

    for k in range(a*a):
        write(mat+k, int(k//a == k % a))
    pos = r = 0
    for j in sorted(set().union(*rows)):
        assert read(pos)//a == j
        for x in range(a):
            write(v+x, 0)
        for i, row in enumerate(rows):
            if j in row:
                assert read(pos)//a == j and read(pos) % a == i
                pos += 1
                for x in range(a):
                    write(v+x, (read(v+x)+read(mat+x*a+i)) % q)
        if pos < len(keys):
            assert read(pos)//a > j
        i = next((x for x in range(a) if read(v+x)), None)
        if i is None:
            continue
        assert steps[r][:2] == (i, j)
        b = rec+r*(a+1)
        write(ids+r, read(len(keys)+i))
        write(b, j)
        inv = pow(read(v+i), -1, q)
        for y in range(a):
            write(b+1+y, read(mat+i*a+y)*inv % q)
        assert words[b+1:b+1+a] == steps[r][2]
        for k in range(a*a):
            write(mat+k, (read(mat+k)-read(v+k//a)*read(b+1+k % a)) % q)
        r += 1

    assert pos == len(keys) and r == len(steps)
    assert words[ids:ids+r] == [xs[i] for i, _, _ in steps]
    bits = [1]*base+[z >> k & 1 for z in words for k in range(w)]+7*[1]
    assert list(map(int, next(lines).split())) == [a, n, code, q, r, w*len(log)]
    assert json.loads(next(lines)) == bits
    assert json.loads(next(lines)) == log
    stats.update(bits=len(bits), actions=len(log), probes=w*len(log), hits=len(keys),
                 writes=sum(x < 0 for x in log), empty=not keys, guard_bits=base+7)


def verify(path):
    stats = Counter()
    with path.open() as lines:
        for a, n in SHAPES:
            for code in range(11 if a == 5 else 1 if a == 4 else 1 << (a*n)):
                for q in (2, 3, 7):
                    check(lines, a, n, code, q, stats)
        assert next(lines, None) is None
    print('pass', dict(sorted(stats.items())))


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
