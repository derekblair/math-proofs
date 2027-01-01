"""Check Lean playback on a dirty, gapped bank, reusing one installation per modulus.

python3 -B check_cut_bit_reuse.py --emit > "$S/Reuse.lean"
lean -M24576 -j1 -DElab.async=false --trust=0 -DwarningAsError=true "$S/Reuse.lean" > "$S/reuse"
python3 -B check_cut_bit_reuse.py --verify "$S/reuse"
"""
import argparse
from pathlib import Path

MODULI = (2, 3, 4, 5, 9, 17)


def emit():
    print("""import MathProofs.DyadicRank.StoredReuseReload
open DyadicRank StoredBit.Stream StoredReuse.Machine

def ports (q x y : Nat) : Code (ZMod q) := [.leaf 1 y, .leaf 1 x]

def body (q : Nat) : Code (ZMod q) :=
  [.gate ⟨2,2,5,none⟩, .gate ⟨0,43,13,some 1⟩, .gate ⟨3,34,34,none⟩,
   .gate ⟨0,20,28,some (-1)⟩, .gate ⟨2,5,5,some 2⟩, .gate ⟨1,2,2,none⟩,
   .leaf 6 3]

def exercise (q : Nat) : IO Unit := do
  let p := ports q 0 0
  let t := body q
  let first := entry p t 0
  let mut b := install 6 (Array.replicate (61*6+3) (Arena.narrow 1 1)) p t 0
  for x in [:q] do
    for y in [:q] do
      b := (fill 6 b (ports q x y)).bank
      let (v,s) := StoredReuse.Machine.play q 6 t.length first 49 b
      b := s.bank
      IO.println s!"{q} {x} {y} {v.val} {s.next} {s.prev} {s.reads} {s.writes}"
      IO.println (String.intercalate " " ((List.range 61).map fun i =>
        toString (StoredBit.Stream.get 6 s.bank i)))
""")
    for q in MODULI:
        print(f'#eval exercise {q}')


def check(lines):
    replies = nonzero = 0
    for q in MODULI:
        for x in range(q):
            for y in range(q):
                v = x*x-3*y
                seed = (v*v+3) % q
                assert list(map(int, next(lines).split())) == [q, x, y, seed, 0, 13, 91, 41]
                words = [63]*61
                words[2:4] = [x, 4*x*v % q]
                words[5:7] = [y, -6*v % q]
                for j, link, a, b, c, value, adjoint in (
                        (13, 20, 0, 0, 3 % q, 3, 1),
                        (20, 28, 2, 2, q, x*x, 2*v),
                        (28, 34, 5, 5, 2 % q, 3*y, -2*v),
                        (34, 43, 20, 28, q-1, v, 2*v),
                        (43, 49, 34, 34, q, v*v, 1),
                        (49, 57, 43, 13, 1, seed, 1),
                        (57, 0, 2, 5, q, x*y, 0)):
                    words[j-4:j+2] = [link, a, b, c, value % q, adjoint % q]
                assert list(map(int, next(lines).split())) == words, (q, x, y)
                nonzero += int(y == 0 and words[6] != 0)
                replies += 1
    assert next(lines, None) is None and nonzero
    print('moduli', MODULI, 'replies', replies, 'words', replies*61,
          'restored links', replies*7, 'nonzero derivatives at zero', nonzero)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--emit', action='store_true')
    mode.add_argument('--verify', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions')
    if args.emit:
        emit()
    else:
        check(iter(args.verify.read_text().splitlines()))
