"""Compare the Lean projection bank with dense simultaneous elimination.

Run with python3 -B and --emit, then give the Lean stdout to --verify.
The generated test supplies both sorted key files and the basis names.
It supplies neither a pivot transcript nor any expected output.
"""
import argparse
import json
from collections import Counter
from itertools import product
from pathlib import Path

from check_cut_pivot import rank, scan


def panels():
    for x, width in product(range(4), repeat=2):
        for mask in range(1 << (x*width)):
            yield width, [{2+j for j in range(width) if mask >> (i*width+j) & 1}
                          for i in range(x)]
    for x in (4, 6):
        yield x, [{2+j for j in range(x) if i != j} for i in range(x)]
    for x, width in ((5, 8), (9, 7)):
        for seed in range(11):
            yield width, [{2+j for j in range(width)
                           if (i+3)*(j+1+seed) % 11 < 5} for i in range(x)]


def keys(rows):
    return sorted(j*len(rows)+i for i, row in enumerate(rows) for j in row)


def cases():
    for run, (width, rows) in enumerate(panels()):
        n, x = width+4, len(rows)
        for q in (2, 3, 5):
            steps, _ = scan(rows, q, Counter())
            basis = [rows[i] for i, _, _ in steps]
            names = [2*(x-i)-1 for i, _, _ in steps]
            w = max(n*x, 2*x, q-1, 2).bit_length()
            base = 1 + run % (w-1)
            yield q, n, rows, basis, names, w, base


def emit():
    print('''import MathProofs.DyadicRank.StoredProjectResult
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def checkProjection (chunks : List String) : IO Unit := do
  for chunk in chunks do
    for line in chunk.splitOn "," do
      match (line.splitOn " ").map String.toNat! with
      | q :: n :: x :: m :: base :: a :: hits :: w :: input =>
        let l : Frame := ⟨a,hits,base+w*m,w⟩
        let dirty := Array.replicate (limit l+w*x*a+7) (Arena.narrow 1 1)
        let b := input.zipIdx.foldl (fun z u =>
          store (base+w*u.2) (Arena.narrow w u.1) z) dirty
        let r := Project.solve q n x m base l b
        IO.println r.2
        IO.println (r.1.toList.map Fin.val)
      | _ => throw (IO.userError "malformed panel")

#eval checkProjection [''')
    inputs = []
    for q, n, rows, basis, names, w, base in cases():
        xs, ys = keys(rows), keys(basis)
        header = [q, n, len(rows), len(xs), base, len(basis), len(ys), w]
        inputs.append(' '.join(map(str, header+xs+ys+names)))
    print(',\n'.join('  "' + ','.join(inputs[i:i+64]) + '"'
                     for i in range(0, len(inputs), 64)) + ']')


def coefficients(q, n, rows, basis):
    """Reduce [B^T | A^T] to [I | C^T] with zero surplus rows."""
    a = len(basis)
    mat = [[int(j in row) for row in basis+rows] for j in range(n)]
    for k in range(a):
        i = next(i for i in range(k, n) if mat[i][k])
        mat[i], mat[k] = mat[k], mat[i]
        inv = pow(mat[k][k], -1, q)
        mat[k] = [x*inv % q for x in mat[k]]
        for i in range(n):
            if i != k:
                mat[i] = [(x-mat[i][k]*y) % q for x, y in zip(mat[i], mat[k])]
    assert not any(any(row) for row in mat[a:])
    return [[mat[k][a+i] for k in range(a)] for i in range(len(rows))]


def selector(q, basis, names, tape):
    """Final selector workspace after the full-rank scan, and word count."""
    a = len(basis)
    assert len(tape) == a
    active = sorted(set().union(*basis))
    mat = [[int(i == k) for k in range(a)] for i in range(a)]
    sample = []
    for _, j, normal in tape:
        sample = [sum(c for c, row in zip(v, basis) if j in row) % q for v in mat]
        mat = [[(x-c*y) % q for x, y in zip(v, normal)] for c, v in zip(sample, mat)]
    assert not any(any(v) for v in mat)
    if active and active[-1] > tape[-1][1]:
        sample = [0]*a
    ids = [names[i] for i, _, _ in tape]
    records = [x for _, j, normal in tape for x in [j]+normal]
    t = len(active)
    reads_writes = (a*a + t*(1+a) + max(0, t-1) + (2+3*a)*len(keys(basis))
                    + (t-a)*a + sum(i+1+4+2*a+4*a*a for i, _, _ in tape))
    return [0]*(a*a) + sample + ids + records, reads_writes


def comparisons(file, target, stats):
    lo, hi, count = 0, len(file), 0
    while lo < hi:
        mid = (lo+hi)//2
        count += 1
        if file[mid] == target:
            stats.update(hits=1)
            return count
        if file[mid] < target:
            lo = mid+1
        else:
            hi = mid
    stats.update(misses=1)
    return count


def reference(q, n, rows, basis, names, w, base, stats):
    x, a = len(rows), len(basis)
    xs, ys = keys(rows), keys(basis)
    tape, _ = scan(basis, q, Counter())
    workspace, selection = selector(q, basis, names, tape)
    c = coefficients(q, n, rows, basis)
    for v, row in zip(c, rows):
        for j in range(n):
            assert sum(u for u, b in zip(v, basis) if j in b) % q == int(j in row)
    # Once per row, clear a coefficients. Each record then takes one
    # target read and four word transfers per coefficient, plus searches.
    searches = 0
    for i in range(x):
        for _, j, _ in tape:
            searches += comparisons(xs, j*x+i, stats)
            for k in range(a):
                searches += comparisons(ys, j*a+k, stats)
    projection = x*(a+a*(1+4*a)) + searches
    words = xs + ys + names + workspace + [u for v in c for u in v]
    assert all(0 <= z < 1 << w for z in words)
    bits = [1]*base + [z >> k & 1 for z in words for k in range(w)] + [1]*7
    stats.update(runs=1, drops=a < rank(rows, range(n)), zero_rank=a == 0,
                 coefficients=x*a, bits=len(bits), guard_bits=base+7,
                 selection_probes=w*selection, projection_probes=w*projection,
                 search_probes=w*searches, probes=w*(selection+projection))
    return w*(selection+projection), bits


def verify(path):
    stats = Counter()
    with path.open() as lines:
        for i, case in enumerate(cases()):
            probes, bits = reference(*case, stats)
            assert int(next(lines)) == probes, ('probes', i, case)
            assert json.loads(next(lines)) == bits, ('bank', i, case)
        assert next(lines, None) is None
    print('factor', dict(sorted(stats.items())))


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
