"""At most two blanks on 25/66 and 25/67. External, with numbered inputs.

After four surviving marks are identified, a full group must still have
four vertices. For each placement with four full groups test seven neighbors
of the second deleted mark. Six already suffice on these tables, once
subsets of more than two neighbors are also considered.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets, vertices
from linked104 import tables66
from good_six import families
from six_contacts93 import compatible


def check_rows(graph):
    # A row of neighbors on the table may be extended to a maximal
    # independent set. Enlargement cannot create a missed independent set.
    levels = independent_sets(graph, 8)
    assert not levels[8]
    full = (1 << len(graph))-1
    rows = [m for level in levels for m in level
            if all(m & graph[v] for v in vertices(full ^ m))]
    sig = [sum(1 << i for i, s in enumerate(levels[7]) if not s & m) for m in rows]
    assert all(sig)  # even one repeated maximal row would miss a seven
    later = [sum(1 << j for j in range(i+1, len(rows)) if not v & sig[j])
             for i, v in enumerate(sig)]
    counts = Counter()

    def visit(chosen, pool):
        if len(chosen) == 6:
            counts[6] += 1
            counts[7] += pool.bit_count()
            # The 2^6 subsets are small enough to check directly.
            unions = [0]
            for i in chosen:
                unions += [u | rows[i] for u in unions]
            assert any(not u & m for j, u in enumerate(unions) if j.bit_count() >= 3
                       for m in levels[9-j.bit_count()])
            return
        while pool.bit_count()+len(chosen) >= 6:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length()-1
            visit(chosen+(i,), pool & later[i])

    visit((), (1 << len(rows))-1)
    return len(rows), len(levels[7]), counts[6], counts[7]


def placement(graph, marks):
    assert len(graph) == 25 and marks.bit_count() == 4 and marks < 1 << 25
    assert not any(graph[i] & marks for i in vertices(marks))
    labels = [g & marks for i, g in enumerate(graph) if not marks >> i & 1]
    assert labels.count(0) == 2
    return tuple(sorted(labels.count(1 << i) for i in vertices(marks)))


def scan(exe, path):
    with path.open('rb') as source:
        digest = sha256()
        for block in iter(lambda: source.read(1024**2), b''):
            digest.update(block)
        assert digest.hexdigest() == '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
        print('67.g', digest.hexdigest(), flush=True)
        for e, totals in [(66, (21493,56589545,0,0,0)), (67, (613285,1574090642,0,0,318))]:
            source.seek(0)
            kw = {'input':tables66()} if e == 66 else {'stdin':source}
            raw = subprocess.check_output([exe, str(e)], **kw)
            lines = raw.splitlines()
            actual = tuple(map(int, lines.pop().split()))
            assert actual == totals and len(lines) == sum(totals[2:])
            print(e, 'tables quadruples zero one two', *actual, sha256(raw).hexdigest(), flush=True)
            groups = Counter()
            results = []
            for line in lines:
                *graph, marks = map(int, line.split())
                private = placement(graph, marks)
                groups[private] += 1
                if private == (4,4,4,4):
                    counts = check_rows(graph)
                    print('full', marks, 'maximal sevens packs6 packs7', *counts, flush=True)
                    results.append(counts)
            print('group sizes', sorted(groups.items()), flush=True)
            assert len(results) == (0 if e == 66 else 9)
            assert not any(row[3] for row in results)


def doubles():
    # Independent regression on the contact argument. Include all ten
    # orbits and every triangle-free graph on disjoint pairs within them.
    count = total = 0
    best = 0
    for labels, good, weight in families():
        for adj in compatible(labels):
            count += 1
            total += weight
            incident = sorted((sum(adj[i].bit_count() for i, pair in enumerate(labels) if a in pair)
                               for a in good), reverse=True)
            best = max(best, incident[1])
            assert incident[1] < 9
    assert (count,total,best) == (75636,19271400,8)
    print('graphs labelled second-largest', count,total,best)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('usage: python3 -IB few106.py executable 67.g')
    scan(*(Path(x).resolve() for x in sys.argv[1:]))
    doubles()
