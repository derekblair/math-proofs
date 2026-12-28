"""Replay the exclusion of the missed double at 127 edges.

Deleting the two leaves and their neighbors gives a triangle-free H
of order 22 and independence cap six. The missed double x has degree
four in H. Each leaf has four exclusive neighbors. Their four sets of
neighbors in H are independent, any two together meet every independent
six of H, and at most one set contains x. Test this last condition and
also the bound of 79 on the edges of H plus the four row lengths.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import extensions, graphs, independent_sets, valid
from six_rows import maximal_sets
from six_tight import current as before
from triple_partitions import external_pass


def layouts():
    # A degree-four cut has order 17 and cap five. The edge floor
    # is 38 and the degree bound is five. No graph catalogue is read.
    counts = []
    for edges in range(38, 43):
        cores = graphs(5, 17, edges)
        counts.append(len(cores))
        for core in cores:
            assert len(core) == 17 and valid(core, 5, edges)
            # Every degree of H lies in [4,6]. Each of the four new
            # neighbors sees three to five old vertices. Equal rows
            # are allowed. Only permutations of the four are skipped.
            for cross in range(12, 21):
                for h in extensions(core, 6, 4, cross, 4):
                    size = edges+cross+4
                    assert len(h) == 22 and valid(h, 6, size)
                    assert h[21] == 15 << 17
                    assert min(map(int.bit_count, h)) == 4
                    yield size, h
    assert counts == [0, 0, 2, 3, 2]
    print('cap-five cores at 38 through 42 edges', counts)


def compatible(rows, miss, n):
    if n == 0:
        yield ()
        return
    for i, m in enumerate(rows):
        rest = [u for u in rows[i+1:] if not miss[u] & miss[m]]
        if len(rest) >= n-1:
            for tail in compatible(rest, miss, n-1):
                yield (m,)+tail


def check(size, h):
    x = 1 << 21
    sets = independent_sets(h, 6)
    sixes = sets[6]
    rows = maximal_sets(h)
    assert len(set(rows)) == len(rows)
    assert set(sixes) == {m for m in rows if m.bit_count() == 6}

    def missed(m):
        return sum(1 << j for j, s in enumerate(sixes) if not m & s)

    miss = {m: missed(m) for m in rows}
    # Enlarging rows preserves the pair condition. Every maximal
    # enlargement misses a six, so two enlargements cannot
    # coincide. This justifies taking four distinct maximal sets.
    assert all(miss.values())
    costs, forced = Counter(), Counter()
    for four in compatible(rows, miss, 4):
        need = 0
        total = 0
        for m in four:
            # The original subset of m must hit every six missed by
            # any of the other three maximal sets. Test x by itself,
            # then minimize the number of entries, allowing even the
            # empty set. These are necessary conditions independently.
            targets = [s for s in sixes if any(not s & b for b in four if b != m)]
            assert all(m & s for s in targets)
            need += any(not m & ~x & s for s in targets)
            total += next(n for n in range(m.bit_count()+1)
                          if any(not u & ~m and all(u & s for s in targets) for u in sets[n]))
        assert need >= 2 and total+size >= 80
        forced[need] += 1
        costs[total] += 1

    # Second search: first choose three rows enlarged off x, then
    # try every unrestricted maximal set as the fourth. Removing x
    # from all maximal sets provides supersets of all rows avoiding x.
    away = sorted({m & ~x for m in rows})
    restricted = {m: missed(m) for m in away}
    assert all(restricted.values())
    triples = 0
    for a, b, c in compatible(away, restricted, 3):
        triples += 1
        blocked = restricted[a] | restricted[b] | restricted[c]
        assert all(blocked & s for s in miss.values())
    assert triples > 0
    assert forced[4] == 0
    return (size, len(rows), len(sixes), forced[2], forced[3], min(costs), triples)


def search():
    records, roots = Counter(), Counter()
    for size, h in layouts():
        records[check(size, h)] += 1
        # The layout returned by the Lean coverage theorem may renumber x.
        # Replay the tag test for every vertex of degree four. A row may
        # enlarge to a maximal set with the distinguished vertex removed.
        rows = maximal_sets(h)
        sixes = independent_sets(h, 6)[6]
        for q, mask in enumerate(h):
            if mask.bit_count() != 4:
                continue
            roots[q] += 1
            x = 1 << q
            pool = rows + [m ^ x for m in rows if m & x]
            tags = {m: int(bool(m & x)) + sum(2 << j for j, s in enumerate(sixes)
                                               if not m & s) for m in pool}
            assert all(tags.values())
            assert next(compatible(pool, tags, 4), None) is None
    assert roots == {0: 4, 21: 6}
    print('checks by degree-four position', sorted(roots.items()))
    print('edges, maximal rows, sixes, two forced, three forced, least total, triples off x, layouts')
    for row, count in sorted(records.items()):
        print(*row, count)
    assert records == {
        (63, 246, 242, 10, 4, 19, 428): 2,
        (64, 225, 221, 4, 4, 20, 178): 2,
        (64, 232, 230, 20, 0, 17, 261): 2,
    }


def current(e):
    for row in before(e):
        if e != 127 or row != (6, 17, 46):
            yield row


def sparse():
    source, external = [], []
    for e in range(126, 131):
        rows = set(current(e))
        lost = {(6, 17, 46)} if e == 127 else set()
        assert set(before(e)) == rows | lost and not rows & lost
        source.append(len(rows))
        filtered = {row for row in rows if external_pass(row)}
        external.append(len(filtered))
    assert source == [398, 386, 304, 197, 91] and sum(source) == 1376
    assert external == [397, 384, 302, 196, 91] and sum(external) == 1370
    print('source', source, sum(source), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    search()
    sparse()
