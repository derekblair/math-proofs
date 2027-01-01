"""Exercise recursive pool construction, selection and projection on one bank.

Run with no arguments for the Python reference. For a separate comparison,
run --emit and give the resulting Lean program’s stdout to --verify.
The input contains the source rows and their names. All directory entries,
selected names, temporary rows and coefficient words start dirty.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_cut_bank_factor import coefficients, comparisons, keys, merge_sort, panels
from check_cut_pivot import depth, rank, scan


def cases():
    for run, (width, rows) in enumerate(panels()):
        x, n = len(rows), width+4
        # Rotate the small exhaustive set through the primes and depths.
        # Run the larger panels at every prime, including J-I of sizes 4 and 6.
        primes = (2, 3, 5)
        for q in (primes if max(x, width) > 3 else [primes[run % 3]]):
            d = (run // 3) % (depth(x)+2) if max(x, width) <= 3 else depth(x)
            names = [2*i+1 for i in range(x)]
            names = names[1::2] + names[::2][::-1]
            blocks = []
            for i, row in enumerate(rows):
                # Include genuinely empty rows, misses and unsorted targets.
                targets = sorted(row, reverse=True)
                if (i+run) % 2:
                    targets = [0] + targets + [n-1]
                blocks.append([len(targets)] + targets)
            size = sum(map(len, blocks))
            w = max(x*n, q, 2*x+1, n).bit_length()
            while w*(size+x+1) > 1 << w:
                w += 1
            base = 1+run % (w-1)
            yield q, n, d, w, base, names, blocks


def layout(x, count):
    """Word offsets from the first header. Allow for both sorts and the table."""
    directory = count+x
    dst = directory+2*x+1
    tmp = dst+x
    out = tmp+count
    end = out+3*(count-x)+3*x*x+4*x
    return directory, dst, tmp, out, end


def emit():
    print('''import MathProofs.DyadicRank.StoredPoolFactor
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def checkPools (chunks : List String) : IO Unit := do
  for chunk in chunks do
    for line in chunk.splitOn "," do
      match (line.splitOn " ").map String.toNat! with
      | q :: n :: d :: w :: src :: a :: count :: dir :: dst :: tmp :: out :: stop :: input =>
        let pos := fun i => src+w*i
        let dirty := Array.replicate (pos stop+7) (Arena.narrow 1 1)
        let b := input.zipIdx.foldl (fun z u =>
          store (pos u.2) (Arena.narrow w u.1) z) dirty
        let r := Pool.factor q n d a src (pos count) (pos dir) (pos dst) (pos tmp)
          (pos out) w (2,n-2) b
        IO.println s!"{r.1} {r.2.1} {r.2.2.1} {r.2.2.2.2}"
        IO.println (r.2.2.2.1.toList.map Fin.val)
      | _ => throw (IO.userError "malformed pool")

#eval checkPools [''')
    inputs = []
    for q, n, d, w, base, names, blocks in cases():
        raw = [z for block in blocks for z in block]
        x, count = len(names), len(raw)
        header = [q, n, d, w, base, x, count, *layout(x, count)]
        assert all(0 <= z < 1 << w for z in raw+names)
        inputs.append(' '.join(map(str, header+raw+names)))
    print(',\n'.join('  "' + ','.join(inputs[i:i+64]) + '"'
                     for i in range(0, len(inputs), 64)) + ']')


def select(bank, pos, rows, names, q, w, stats):
    """Leave untouched slots of a deficient scan in their previous states."""
    a = len(rows)
    tape, _ = scan(rows, q, Counter())
    active = sorted(set().union(*rows))
    mat = [[int(i == k) for k in range(a)] for i in range(a)]
    for _, j, normal in tape:
        sample = [sum(c for c, row in zip(v, rows) if j in row) % q for v in mat]
        mat = [[(x-c*y) % q for x, y in zip(v, normal)] for c, v in zip(sample, mat)]
    if active:
        if not tape or active[-1] != tape[-1][1]:
            sample = [0]*a
        bank[pos+a*a:pos+a*a+a] = sample
    bank[pos:pos+a*a] = [z for v in mat for z in v]
    ids = pos+a*a+a
    kept = [names[i] for i, _, _ in tape]
    bank[ids:ids+len(kept)] = kept
    records = [z for _, j, normal in tape for z in [j]+normal]
    bank[ids+a:ids+a+len(records)] = records
    t = len(active)
    transfers = (a*a + t*(1+a) + max(0, t-1) + (2+3*a)*len(keys(rows))
                 + (t-len(tape))*a + sum(i+1+4+2*a+4*a*a for i, _, _ in tape))
    stats.update(selection=w*transfers)
    return kept, tape


def reference(q, n, d, w, base, names, blocks, stats):
    x = len(names)
    raw = [z for block in blocks for z in block]
    directory, dst, tmp, out, end = layout(x, len(raw))
    bank = raw + names + [(1 << w)-1]*(end-directory)
    return factor(q, n, d, w, base, names, blocks, stats, bank, 0, directory, dst, tmp, out)


def factor(q, n, d, w, base, names, blocks, stats, bank, cursor, directory, dst, tmp, out,
           shore=None):
    """Continue on the given bank, preserving words left over from preparation."""
    lo, hi = (2, n-2) if shore is None else shore
    x, end = len(names), len(bank)
    data = dict(zip(names, blocks))
    for name in names:
        bank[directory+name] = base+w*cursor
        cursor += len(data[name])
    assert base+w*directory <= 1 << w
    stages = Counter(directory=3*w*x)

    def gather(pool):
        stream = [z for name in pool for z in data[name]]
        bank[tmp:tmp+len(stream)] = stream
        stages.update(gather=w*(3*len(pool)+2*len(stream)))
        stats.update(gathers=1, blocks=len(pool))

    def prepare(pool, start):
        rows = [[j for j in data[name][1:] if lo <= j < hi] for name in pool]
        seq = [j*len(pool)+i for i, row in enumerate(rows) for j in row]
        stop = start+len(seq)
        bank[start:stop] = seq
        sort = merge_sort(bank, start, stop, stop)
        assert bank[start:stop] == keys(rows)
        stages.update(emit=w*(sum(len(data[name]) for name in pool)+len(seq)), sort=w*sort)
        return rows, stop

    def choose(pool, start):
        rows, stop = prepare(pool, start)
        a = len(pool)
        bank[stop:stop+a] = pool
        stages.update(copy_in=2*w*a)
        kept, tape = select(bank, stop+a, rows, pool, q, w, stages)
        return kept, tape, rows

    def recurse(pool, depth_left, dest):
        if depth_left and len(pool) > 1:
            mid = len(pool)//2
            left = recurse(pool[:mid], depth_left-1, dest)
            right = recurse(pool[mid:], depth_left-1, dest+len(left))
            pool = left+right
            assert bank[dest:dest+len(pool)] == pool
            stats.update(joins=1, empty_joins=not pool)
        gather(pool)
        kept, _, _ = choose(pool, out)
        bank[dest:dest+len(kept)] = kept
        stages.update(copy_out=2*w*len(kept))
        stats.update(nodes=1, candidates=len(pool), kept=len(kept))
        return kept

    chosen = recurse(names, d, dst)
    gather(chosen)
    rows, mid = prepare(names, out)
    _, tape, basis = choose(chosen, mid)
    a = len(chosen)
    assert a == len(tape) == rank(rows, range(n), q)
    assert bank[dst:dst+a] == chosen
    # Solve the simultaneous dense system independently of the pivot records.
    c = coefficients(q, n, rows, basis)
    for v, row in zip(c, rows):
        for j in range(n):
            assert sum(z for z, b in zip(v, basis) if j in b) % q == int(j in row)
    xs, ys = keys(rows), keys(basis)
    table = mid+len(ys)+2*a*a+4*a
    bank[table:table+x*a] = [z for v in c for z in v]
    searches = 0
    for i in range(x):
        for _, j, _ in tape:
            searches += comparisons(xs, j*x+i, stats)
            for k in range(a):
                searches += comparisons(ys, j*a+k, stats)
    stages.update(projection=w*(x*(a+a*(1+4*a))+searches))
    probes = sum(stages.values())
    assert len(bank) == end and all(0 <= z < 1 << w for z in bank)
    bits = [1]*base + [z >> k & 1 for z in bank for k in range(w)] + [1]*7
    stats.update(stages)
    stats.update(runs=1, drops=a < rank(rows, range(n)), zero_rank=a == 0,
                 coefficients=x*a, bits=len(bits), guard_bits=base+7, probes=probes)
    return [a, len(xs), len(ys), probes], bits


def check(lines=None):
    stats = Counter()
    for i, case in enumerate(cases()):
        expected, bits = reference(*case, stats)
        if lines is not None:
            actual = list(map(int, next(lines).split()))
            assert actual == expected, ('counts', i, case, actual, expected)
            assert json.loads(next(lines)) == bits, ('bank', i, case)
    if lines is not None:
        assert next(lines, None) is None
    print('pool comparison' if lines is not None else 'pool Python', dict(sorted(stats.items())))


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
