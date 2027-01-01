"""Exact budget of 48 after a degree-seven deletion with 76 edges.

For each enlarged pack test every possible shrinkage to 48 entries.
A 49-entry pack needs just one edge removed. For each possible edge
we may discard it if an independent seven misses both neighborhoods.
All remaining order-34 images must have an eight leaving less than 69.
Separately, on the marked placements test six enlarged rows back to
order 33. This price applies only through a deleted row of length six.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import vertices, valid
from tight_chain import build
from few106 import check_rows


def independent(g, pool, k):
    if not k:
        return True
    while pool.bit_count() >= k:
        bit = pool & -pool
        pool ^= bit
        if independent(g, pool & ~g[bit.bit_length()-1], k-1):
            return True
    return False


def expected(path):
    rows = path.read_text().splitlines()
    assert rows.pop(0).split() == 'order edges cores lists minima blank0 blank1 blank2 packs extended'.split()
    bases = [(18,30,1),(18,31,15),(18,32,382),(19,37,11),(19,38,417),(19,39,10447),
             (19,40,172534),(20,44,15),(20,45,479),(20,46,10119)]
    counts = Counter()
    for line, base in zip(rows, bases, strict=True):
        q,c,n,lists,roots,t0,t1,t2,packs,extended = map(int,line.split())
        assert (q,c,n) == base and lists >= roots >= 0 and packs >= extended >= 0
        assert min(t0,t1,t2) >= 0
        counts[q,c,7] = extended
        for t, total in enumerate((t0,t1,t2)):
            counts[q,c,t] = total
    assert counts[18,30,7] == 256 and counts[20,44,2] == 15
    return counts


def test(lines, counts):
    actual = Counter()
    digest = sha256()
    placements, packs = [], []
    for raw in sorted(lines):
        marked = raw.startswith('marks ')
        data = tuple(map(int,raw.removeprefix('marks ').split()))
        table = data[:26]
        assert len(table) == 26 and sum(r.bit_count() for r in table) == 152
        q = 25-table[25].bit_count()
        assert 18 <= q <= 20 and table[25] == (1<<25)-(1<<q)
        mass = sum((r & ((1<<q)-1)).bit_count() for r in table[:q])
        assert mass % 2 == 0
        if marked:
            mask, = data[26:]
            assert 0 <= mask < 1<<26 and mask.bit_count() == 4
            assert not any(table[i] & mask for i in vertices(mask))
            labels = [r & mask for i,r in enumerate(table) if not mask >> i & 1]
            t = labels.count(0)
            assert t <= 2
            sizes = tuple(sorted(labels.count(1<<a) for a in vertices(mask)))
            placements.append((t,sizes,table))
        else:
            assert len(data) == 33
            packs.append(data)
            t = 7
        actual[q,mass//2,t] += 1
        digest.update((' '.join(raw.split())+'\n').encode())
    assert actual == counts
    print('trace rows', len(lines), 'normalized sorted sha256',digest.hexdigest())
    summary = Counter()
    for t,sizes,table in placements:
        assert valid(table,7,76)
        # check_rows rules out repeats via the missed sevens and checks
        # all larger subsets if any six pass the pair test.
        _,_,six,_ = check_rows(table)
        summary[t,sizes,six] += 1
    print('blanks, private sizes, six packs and multiplicities', sorted(summary.items()),flush=True)
    full = (1 << 34)-1
    sizes, cuts = Counter(), Counter()
    for data in packs:
        table, rows = data[:26], data[26:]
        assert len(rows) == 7
        size = sum(r.bit_count() for r in rows)
        sizes[size] += 1
        if size < 48:
            continue
        graph = build(table, rows)
        assert len(graph) == 34 and valid(graph, 8, 83+size)
        assert size <= 49
        candidates = []
        if size == 48:
            candidates.append(graph)
        else:
            for i, row in enumerate(rows, 26):
                for v in vertices(row):
                    if independent(graph, full & ~(graph[i] | graph[v]), 7):
                        continue
                    g = list(graph)
                    g[i] ^= 1 << v
                    g[v] ^= 1 << i
                    candidates.append(g)
        for g in candidates:
            assert sum(r.bit_count() for r in g) == 262
            values = []
            for i, r in enumerate(g):
                if r.bit_count() == 8:
                    left = full ^ (r | (1 << i))
                    values.append(sum((g[j] & left).bit_count() for j in vertices(left))//2)
            cuts[min(values)] += 1
    print('enlarged entries and multiplicities',sorted(sizes.items()))
    print('minimum cut at an eight and multiplicities',sorted(cuts.items()))
    assert max(cuts,default=0) < 69


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB strike108.py counts < trace')
    test(sys.stdin.readlines(), expected(Path(sys.argv[1])))
