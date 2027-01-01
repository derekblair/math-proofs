"""Check repeated row inputs through compaction, recursive selection and projection.

Run python3 -B check_cut_bank_raw.py for the Python checks. For a separate
comparison, run --emit and pass the Lean program's plain stdout to --verify.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from check_cut_bank_pool import cases, factor
from check_cut_pivot import depth, rank


def inputs():
    for i, (q, n, d, w, base, names, blocks) in enumerate(cases()):
        raw = []
        for k, block in enumerate(blocks):
            row = block[1:]
            # Both separated duplicates and adjacent runs, including misses.
            rep = row + row[::-1] + row[(i+k) % 2::2]
            raw.extend([len(rep)] + rep)
        a = len(names)
        v = len(raw)-a
        src = len(raw)+a
        directory = src+a+2*v
        dst = directory+2*a+1
        tmp = dst+a
        out = tmp+len(raw)
        end = out+3*v+3*a*a+4*a
        while base+w*directory > 1 << w:
            w += 1
        assert max(raw+names+[q, n*a]) < 1 << w
        yield [q, n, d, w, base, a, len(raw), src, directory, dst, tmp, out, end], raw+names


def emit():
    print('''import MathProofs.DyadicRank.StoredPoolRaw
open DyadicRank
open DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

def checkRawPools (chunks : List String) : IO Unit := do
  for chunk in chunks do
    for line in chunk.splitOn "," do
      match (line.splitOn " ").map String.toNat! with
      | q :: n :: d :: w :: raw :: a :: names :: src :: dir :: dst :: tmp :: out :: stop :: input =>
        let pos := fun i => raw+w*i
        let dirty := Array.replicate (pos stop+7) (Arena.narrow 1 1)
        let b := input.zipIdx.foldl (fun z u =>
          store (pos u.2) (Arena.narrow w u.1) z) dirty
        let r := Pool.fromRaw q n d a raw (pos src) (pos names) (pos dir) (pos dst)
          (pos tmp) (pos out) w (2,n-2) b
        IO.println s!"{r.1} {r.2.1} {r.2.2.1} {r.2.2.2.2}"
        IO.println (r.2.2.2.1.toList.map Fin.val)
      | _ => throw (IO.userError "malformed raw pool")

#eval checkRawPools [''')
    lines = [' '.join(map(str, header+data)) for header, data in inputs()]
    print(',\n'.join('  "' + ','.join(lines[i:i+64]) + '"'
                     for i in range(0, len(lines), 64)) + ']')


def compact(bank, w, count, src, directory, stats):
    """Meter each load and store. The sort spare and unread suffix share the bank."""
    probes = 0

    def load(i):
        nonlocal probes
        assert 0 <= i < directory
        probes += w
        return bank[i]

    def store(i, value):
        nonlocal probes
        assert src <= i < directory and 0 <= value < 1 << w
        probes += w
        bank[i] = value

    def sort(lo, hi, spare):
        if hi-lo < 2:
            return
        mid = (lo+hi+1)//2
        sort(lo, mid, spare)
        sort(mid, hi, spare)
        i, j = lo, mid
        for k in range(hi-lo):
            x = load(i) if i < mid else None
            y = load(j) if j < hi else None
            if y is None or (x is not None and x <= y):
                store(spare+k, x)
                i += 1
            else:
                store(spare+k, y)
                j += 1
        for k in range(hi-lo):
            store(lo+k, load(spare+k))

    blocks = []
    cursor, dst = 0, src
    while cursor < count:
        m = load(cursor)
        original = bank[cursor+1:cursor+1+m]
        start = dst+1
        for i in range(m):
            store(start+i, load(cursor+1+i))
        sort(start, start+m, start+m)
        assert bank[start:start+m] == sorted(original)
        p = kept = 0
        for i in range(m):
            x = load(start+i)
            if p <= x:
                store(start+kept, x)
                kept += 1
            p = max(p, x+1)
        store(dst, kept)
        clean = sorted(set(original))
        block = bank[dst:start+kept]
        assert block == [len(clean)]+clean
        blocks.append(block)
        dst = start+kept
        cursor += m+1
    assert cursor == count
    v = count-len(blocks)
    assert probes <= w*(2*len(blocks)+(5+6*v.bit_length())*v)
    stats.update(compaction=probes, raw_targets=v, removed=src+count-dst,
                 scratch_words=sum(z != (1 << w)-1 for z in bank[dst:directory]))
    return blocks, probes


def budget(q, n, d, w, v, names, support):
    """Compute fullPrice using dense elimination in original row order."""
    def dimensions(pool):
        return len(pool), sum(len(support[i]) for i in pool), sum(
            2 <= j < n-2 for i in pool for j in support[i])

    def select(pool):
        mat = [[int(j in support[i]) for j in range(2, n-2)] for i in pool]
        kept = []
        for j in range(n-4):
            k = next((i for i, row in enumerate(mat) if row[j]), None)
            if k is None:
                continue
            kept.append(pool[k])
            normal = [x*pow(mat[k][j], -1, q) % q for x in mat[k]]
            mat = [[(x-row[j]*y) % q for x, y in zip(row, normal)] for row in mat]
        return kept

    def meter(a, m):
        return 4*m*depth(m) + 5*m + 10*a + 4*a*a + 5*a*m + 4*a**3

    def collect(a, u, m):
        return a+u+m+6*m*m.bit_length()

    def tree(pool, h):
        cost = 0
        if h and len(pool) > 1:
            k = len(pool)//2
            left, c = tree(pool[:k], h-1)
            right, e = tree(pool[k:], h-1)
            pool, cost = left+right, c+e
        a, u, m = dimensions(pool)
        cost += 6*a+3*u + collect(a, u, m) + 6*a + meter(a, m)
        return select(pool), cost

    chosen, layers = tree(names, d)
    x, u, m = dimensions(names)
    a, t, k = dimensions(chosen)
    raw = 2*x+(5+6*v.bit_length())*v
    setup = 3*x+layers+6*a+3*t
    lookup = max(1, m.bit_length()) + a*(4+max(1, k.bit_length()))
    project = collect(x, u, m) + collect(a, t, k) + 3*a + meter(a, k) + x*(a+a*(1+lookup))
    return chosen, w*(raw+setup+project)


def reference(header, data, stats):
    q, n, d, w, base, x, count, src, directory, dst, tmp, out, end = header
    names = data[count:]
    bank = data + [(1 << w)-1]*(end-src)
    blocks, front = compact(bank, w, count, src, directory, stats)
    assert len(blocks) == x
    prefix = bank[:directory]
    counts, bits = factor(q, n, d, w, base, names, blocks, stats,
                          bank, src, directory, dst, tmp, out)
    counts[-1] += front
    stats.update(probes=front)

    def read(pos):
        assert 0 <= pos < end
        return sum(bits[base+w*pos+k] << k for k in range(w))

    assert [read(i) for i in range(directory)] == prefix
    assert prefix[:src] == data and all(bits[:base]+bits[-7:])
    support = {}
    raw, cursor = 0, src
    for name in names:
        h = read(directory+name)
        assert h == base+w*cursor
        m = data[raw]
        support[name] = set(data[raw+1:raw+1+m])
        raw += m+1
        assert [read(cursor+1+i) for i in range(read(cursor))] == sorted(support[name])
        cursor += read(cursor)+1
    assert raw == count
    chosen, cap = budget(q, n, d, w, count-x, names, support)
    a, m, k, probes = counts
    assert probes <= cap
    stats.update(budget=cap)
    assert [read(dst+i) for i in range(a)] == chosen
    assert a == rank([support[i] for i in names], range(2, n-2), q)
    for pool, start, size in [(names, out, m), (chosen, out+m, k)]:
        keys = [j*len(pool)+i for j in range(2, n-2)
                for i, name in enumerate(pool) if j in support[name]]
        assert [read(start+i) for i in range(size)] == keys
    table = out+m+k+2*a*a+4*a
    for i, name in enumerate(names):
        c = [read(table+i*a+l) for l in range(a)]
        assert all(z < q for z in c)
        for j in range(2, n-2):
            assert sum(z for z, y in zip(c, chosen) if j in support[y]) % q == int(j in support[name])
    return counts, bits


def check(lines=None):
    stats = Counter()
    for i, (header, data) in enumerate(inputs()):
        counts, bits = reference(header, data, stats)
        if lines is not None:
            actual = list(map(int, next(lines).split()))
            assert actual == counts, ('counts', i, header, actual, counts)
            assert json.loads(next(lines)) == bits, ('bank', i, header)
    if lines is not None:
        assert next(lines, None) is None
    print('raw comparison' if lines is not None else 'raw Python', dict(sorted(stats.items())))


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
