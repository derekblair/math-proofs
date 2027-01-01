"""Compare packed Lean occurrence chains, stamps and transfer counts with file order.

With the StoredBucketCost object and dependencies on LEAN_PATH, use private
scratch S and hold the serial build lock for the middle step.
python3 -B check_cut_bit_buckets.py --emit > "$S/Buckets.lean"
lean -M24576 -j1 -DElab.async=false --trust=0 -DwarningAsError=true "$S/Buckets.lean" > "$S/buckets"
python3 -B check_cut_bit_buckets.py --verify "$S/buckets"
"""
import argparse
from collections import Counter
from pathlib import Path

from check_cut_bank_acquire import encode
from check_cut_bit_stamps import cases as stamp_cases, weights


def cases():
    yield from stamp_cases()
    # Repeated arcs across field-width transitions and a long single chain.
    for size in (7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129):
        n = 4
        seq = [(0, 1+j % 3) for j in range(size-n)]
        for x in range(n):
            seq.insert(x*size//n, (n, x))
        yield n, 3, seq
    for n in (2, 4, 8, 16):
        seq = [(x, (x+k) % n) for k in (1, n-1, 1) for x in range(n)]
        for x in range(n):
            seq.insert(3*x, (n, n-1-x))
        yield n, 1, seq


def emit():
    print('''import MathProofs.DyadicRank.StoredBucketCost
open DyadicRank StoredWalk

def inspectBuckets (n p extra : Nat) (file : String) : IO Unit := do
  let u := (file.toList.map fun c => Arena.narrow 1 (if c = '1' then 1 else 0)).toArray
  let s := File.shape p n 2 u
  let w := Bucket.width s
  let b := Array.replicate (Bucket.span s + extra) (Arena.narrow 1 1)
  let a := Bucket.ingest p n 2 u b
  let r := Bucket.compact n w a
  let q := Stamp.measure r.1
  IO.println s!"H {w} {a.heap.size} {a.used} {a.reads} {a.writes} {a.probes} {r.2}"
  IO.println s!"C {r.1.reads} {r.1.writes} {q.1} {q.2} {Bucket.probes p n 2 u b} {Bucket.work p n 2 u b}"
  for i in [:n+2*a.used] do IO.println s!"W {StoredBit.Stream.get w a.heap i}"
  for c in a.heap.extract (Bucket.span s) a.heap.size do IO.println s!"T {c.val}"
  for i in r.1.starts do IO.println s!"B {i}"
  for y in r.1.data do IO.println s!"V {y.val}"
''')
    for i, (n, p, seq) in enumerate(cases()):
        data = encode(n, 2, weights(n, p), seq)
        print(f'#eval inspectBuckets {n} {p} {i % 5} "{"".join(map(str, data))}"')


def expected(n, p, seq, extra, counts):
    arcs = [(x, y) for x, y in seq if x != n]
    e = len(arcs)
    assert e+n == len(seq) and p > 0
    w = (n+e).bit_length()
    # Use positions in file order, with no pointer updates or traversal.
    rows = [[y for x, y in reversed(arcs) if x == j] for j in range(n)]
    compact = [list(dict.fromkeys(row)) for row in rows]
    d = sum(map(len, compact))
    walks = sum(len(compact[y]) for row in compact for y in row)
    probes = 2*(n+e)*n.bit_length()
    bits = probes + (2*n+6*e)*w
    work = 4*n+7*e+1+5*d
    yield f'H {w} {(n+2*e)*w+extra} {e} {e} {n+3*e} {probes} {n+2*e}'
    yield f'C {n+3*e} {2*n+1+2*d} {walks} {3*d} {bits} {work}'

    def last(x, end):
        return max((j+1 for j in range(end) if arcs[j][0] == x), default=0)

    for x in range(n):
        yield f'W {last(x, e)}'
    for j, (x, y) in enumerate(arcs):
        yield f'W {y}'
        yield f'W {last(x, j)}'
    for _ in range(extra):
        yield 'T 1'
    for j in range(n+1):
        yield f'B {sum(map(len, compact[:j]))}'
    for row in compact:
        for y in row:
            yield f'V {y}'
    counts.update(files=1, heads=n, nodes=e, distinct=d, walks=walks, tail_bits=extra,
                  pair_probes=probes, packed_probes=bits-probes, work=work)


def verify(path):
    lines = iter(path.read_text().splitlines())
    counts = Counter()
    for i, case in enumerate(cases()):
        for j, want in enumerate(expected(*case, i % 5, counts)):
            got = next(lines, None)
            assert got == want, (i, j, want, got)
    assert next(lines, None) is None
    assert counts['nodes'] > counts['distinct'] > 0 and counts['tail_bits'] > 0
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
