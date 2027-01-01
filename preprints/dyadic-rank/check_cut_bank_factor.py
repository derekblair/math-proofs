"""Compare the Lean projection bank with dense simultaneous elimination.

Run with python3 -B and --emit, then give the Lean stdout to --verify.
By default the test supplies two sorted key files and the basis names.
Add --rows to both invocations to start from length-prefixed rows and
names instead. Neither input includes a pivot transcript or any answers.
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
    # Force each spare buffer in turn to extend past the coefficient table.
    for x in (1, 6):
        yield 15, [set(range(2, 17)) for _ in range(x)]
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


def serial(n, rows):
    # Two misses bracket the descending in-range targets in each row.
    return [z for row in rows for z in [len(row)+2, n-1, *sorted(row, reverse=True), 0]]


def emit(use_rows=False):
    if use_rows:
        module = 'StoredProjectRows'
        layout = '''let src := base
        let basis := src+w*(m+3*x)
        let names := basis+w*(hits+3*a)
        let dst := names+w*a
        let l : Frame := ⟨a,hits,dst+w*m,w⟩
        let size := max (max (dst+2*w*m) (l.base+2*w*l.m)) (limit l+w*x*a)'''
        call = '''Project.fromRows q n x a src basis names dst w (2,n-2) b
        unless r.1 == m && r.2.1 == hits do
          throw (IO.userError "wrong key counts")
        let r := r.2.2'''
    else:
        module = 'StoredProjectResult'
        layout = 'let l : Frame := ⟨a,hits,base+w*m,w⟩'
        call = 'Project.solve q n x m base l b'
    print('''import MathProofs.DyadicRank.MODULE
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def checkProjection (chunks : List String) : IO Unit := do
  for chunk in chunks do
    for line in chunk.splitOn "," do
      match (line.splitOn " ").map String.toNat! with
      | q :: n :: x :: m :: base :: a :: hits :: w :: input =>
        LAYOUT
        let dirty := Array.replicate (SIZE+7) (Arena.narrow 1 1)
        let b := input.zipIdx.foldl (fun z u =>
          store (base+w*u.2) (Arena.narrow w u.1) z) dirty
        let r := CALL
        IO.println r.2
        IO.println (r.1.toList.map Fin.val)
      | _ => throw (IO.userError "malformed panel")

#eval checkProjection ['''.replace('MODULE', module).replace('LAYOUT', layout)
          .replace('SIZE', 'size' if use_rows else 'limit l+w*x*a').replace('CALL', call))
    inputs = []
    for q, n, rows, basis, names, w, base in cases():
        xs, ys = keys(rows), keys(basis)
        header = [q, n, len(rows), len(xs), base, len(basis), len(ys), w]
        files = serial(n, rows)+serial(n, basis) if use_rows else xs+ys
        assert all(0 <= u < 1 << w for u in files+names)
        inputs.append(' '.join(map(str, header+files+names)))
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


def merge_sort(bank, lo, hi, tmp):
    """Return word transfers, sharing one scratch start across the tree."""
    if hi-lo <= 1:
        return 0
    mid = (lo+hi+1)//2
    cost = merge_sort(bank, lo, mid, tmp) + merge_sort(bank, mid, hi, tmp)
    i, j = lo, mid
    for k in range(hi-lo):
        cost += (i < mid) + (j < hi) + 1
        if j == hi or (i < mid and bank[i] <= bank[j]):
            bank[tmp+k] = bank[i]
            i += 1
        else:
            bank[tmp+k] = bank[j]
            j += 1
    bank[lo:hi] = bank[tmp:tmp+hi-lo]
    return cost + 2*(hi-lo)


def prepare(n, rows, basis, names, w, words, stats):
    """Overlay the two sorts and final projection in execution order."""
    m, hits = len(keys(rows)), len(keys(basis))
    bank = [(1 << w)-1] * max(2*m, m+2*hits, len(words))
    source = serial(n, rows) + serial(n, basis)
    file = iter(source)
    pos = sorting = 0
    for pool in (rows, basis):
        start = pos
        for i in range(len(pool)):
            for _ in range(next(file)):
                j = next(file)
                if 2 <= j < n-2:
                    bank[pos] = j*len(pool)+i
                    pos += 1
        sorting += merge_sort(bank, start, pos, pos)
        assert bank[start:pos] == keys(pool)
    assert next(file, None) is None and pos == m+hits
    bank[pos:pos+len(names)] = names
    pos += len(names)
    assert bank[:pos] == words[:pos]
    bank[pos:len(words)] = words[pos:]
    emission = len(source)+m+hits
    copy = 2*len(names)
    stats.update(emit_probes=w*emission, sort_probes=w*sorting, copy_probes=w*copy,
                 emitted=m+hits, skipped=2*(len(rows)+len(basis)))
    return source+names+bank, emission+sorting+copy


def reference(q, n, rows, basis, names, w, base, stats, use_rows=False):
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
    preparation = 0
    if use_rows:
        words, preparation = prepare(n, rows, basis, names, w, words, stats)
    assert all(0 <= z < 1 << w for z in words)
    bits = [1]*base + [z >> k & 1 for z in words for k in range(w)] + [1]*7
    probes = w*(preparation+selection+projection)
    stats.update(runs=1, drops=a < rank(rows, range(n)), zero_rank=a == 0,
                 coefficients=x*a, bits=len(bits), guard_bits=base+7,
                 selection_probes=w*selection, projection_probes=w*projection,
                 search_probes=w*searches, probes=probes)
    return probes, bits


def verify(path, use_rows=False):
    stats = Counter()
    with path.open() as lines:
        for i, case in enumerate(cases()):
            probes, bits = reference(*case, stats, use_rows)
            assert int(next(lines)) == probes, ('probes', i, case)
            assert json.loads(next(lines)) == bits, ('bank', i, case)
        assert next(lines, None) is None
    print('rows' if use_rows else 'factor', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows', action='store_true', help='use length-prefixed row inputs')
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--emit', action='store_true')
    mode.add_argument('--verify', type=Path)
    args = parser.parse_args()
    if args.emit:
        emit(args.rows)
    else:
        verify(args.verify, args.rows)
