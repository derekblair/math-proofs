"""Audit first-mask partitions directly from Lean and model full pool filters.

Count a follows comparison for each pool entry on every admissible choice,
even the last. These are search counts, not measured kernel time or memory.
"""
from ast import literal_eval
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_replay import FAMILY, induced


def partitions(text):
    jobs = defaultdict(list)
    for i, g, k, d, t, lo, hi in re.findall(
            r'private theorem slice\w+_(\d+) : Between \(completions (\w+) (\d+) (\d+) (\d+)\)'
            r'\s+\([^)]*\) (\d+) (\d+) :=', text):
        parts = jobs[g, int(k), int(d), int(t), '']
        assert len(parts) == int(i)
        parts.append((int(lo), int(hi)))
    for i, g, k, d, t, grow, lo, hi in re.findall(
            r'private theorem empty\w+_(\d+) : budgetChunk (\w+) (\d+) (\d+) (\d+) '
            r'(true|false) (\d+) (\d+) = \[\]', text):
        parts = jobs[g, int(k), int(d)+1, int(t), grow]
        assert len(parts) == int(i)
        parts.append((int(lo), int(hi)))
    goals = re.findall(r'theorem \w+ : (?:completions|coversCuts|survivors) '
                       r'(\w+) (\d+) (\d+) (\d+) (true|false)?', text)
    assert len(goals) == len(jobs)
    assert set(jobs) == {(g, int(k), int(d), int(t), grow) for g, k, d, t, grow in goals}
    assert sum(map(len, jobs.values())) == text.count(': Between (') + text.count(': budgetChunk ')
    for parts in jobs.values():
        prev = 0
        for i, (lo, hi) in enumerate(parts):
            assert lo == prev and (hi == 0) == (i == len(parts)-1)
            assert not hi or lo < hi
            prev = hi
    return jobs


@lru_cache(3)
def pool_data(g, k, grow):
    alpha, rows = induced(g)
    full = len(alpha)-1
    assert alpha[full] <= k
    if grow:
        # Maximality by single-vertex extensions, independently of row size.
        rows = sorted(a for a in rows if all(a >> i & 1 or a & adj for i, adj in enumerate(g)))
    sizes = [0 if grow else a.bit_count() for a in rows]
    # A disjoint independent k-set exists iff the common unused set has
    # independence number k. Allow repeated choices when this test permits.
    onward = []
    for i, a in enumerate(rows):
        unused = full ^ a
        onward.append(sum(1 << j for j in range(i, len(rows)) if alpha[unused & ~rows[j]] < k))
    return alpha, rows, sizes, onward


def replay(g, k, d, t, mode, parts):
    alpha, rows, sizes, onward = pool_data(g, k, mode == 'true')
    leaves = kept = 0
    chosen = [0]*d

    def visit(pool, left, budget):
        nonlocal leaves, kept
        if not left:
            leaves += 1
            if mode:
                groups = [(len(alpha)-1, 0)]
                for a in chosen:
                    groups += [(unused & ~a, n+1) for unused, n in groups]
                kept += all(alpha[unused]+n <= k+1 for unused, n in groups)
            else:
                assert not budget
            return 0
        width = pool.bit_count()
        cost = 0
        while pool:
            bit = pool & -pool
            i = bit.bit_length()-1
            remaining = budget-sizes[i]
            if remaining < (left-1)*sizes[i]:
                break
            if mode or remaining <= (left-1)*k:
                chosen[d-left] = rows[i]
                cost += width + visit(pool & onward[i], left-1, remaining)
            pool ^= bit
        return cost

    # Process the first masks in numerical order, using the entire row pool
    # for each subsequent choice regardless of interval boundaries.
    cost = [0]*len(parts)
    peak = [0]*len(parts)
    j = 0
    for i, a in sorted(enumerate(rows), key=lambda pair: pair[1]):
        while parts[j][1] and a >= parts[j][1]:
            j += 1
        assert parts[j][0] <= a
        if d*sizes[i] <= t and (mode or t-sizes[i] <= (d-1)*k):
            chosen[0] = a
            work = len(rows) + visit(onward[i], d-1, t-sizes[i])
            cost[j] += work
            peak[j] = max(peak[j], work)
    assert not kept
    if len(g) == 20 and mode:
        limit = 200_000 if mode == 'true' else 250_000
        assert all(0 < total <= limit or total == single > limit
                   for total, single in zip(cost, peak))
    return cost, leaves, kept


def main():
    inputs = ['TightOrders', 'CutFive', 'PackFirst'] + [f'RowBatch{i:02}' for i in range(9)]
    sources = '\n'.join((FAMILY/f'Ramsey{module}.lean').read_text() for module in inputs)
    graphs = {name: tuple(literal_eval(raw)) for name, raw in re.findall(
        r'def ((?:tight|graph|mask|core)[\d_]+) : List ℕ :=\s*(\[[\d, ]+\])', sources)}
    print('module searches intervals peak_search peak_interval pair_leaves')
    for module, count in [('TightFloors', 4), ('TightRows', 4), ('TightImages', 1),
                          ('CutTo44From15', 7), ('CutTo51From15', 7), ('CutTo52From14', 2),
                          ('CutTo52From15', 7), ('CutTo52From16', 5), ('Block19E37', 33),
                          ('Block20E44', 30)]:
        jobs = partitions((FAMILY/f'Ramsey{module}.lean').read_text())
        assert len(jobs) == count
        totals, intervals = [], []
        leaves = survivors = 0
        by_degree = defaultdict(list)
        for (g, k, d, t, mode), parts in sorted(jobs.items()):
            costs, n, passed = replay(graphs[g], k, d, t, mode, parts)
            if module == 'Block20E44':
                assert (k, d, t) in {(6, 4, 16), (6, 5, 23)}
                assert len(graphs[g]) == 20 and sum(x.bit_count() for x in graphs[g]) == 88
                by_degree[d].append((g, mode, costs, n))
            totals.append(sum(costs))
            intervals.extend(costs)
            leaves += n
            survivors += passed
        print(module, len(jobs), len(intervals), max(totals), max(intervals), leaves)
        if module.startswith('CutTo'):
            limit = {'CutTo52From14': 245_000, 'CutTo52From15': 200_000}.get(module, 64_000)
            assert max(intervals) <= limit
        if module == 'Block19E37':
            assert (leaves, survivors) == (135, 0)
            print('Block19E37 survivors', survivors)
        if module == 'Block20E44':
            for d, expected in [(4, 367), (5, 0)]:
                rows = by_degree[d]
                assert [g for g, _, _, _ in rows] == [f'core{i:02}' for i in range(15)]
                assert sum(mode == 'true' for _, mode, _, _ in rows) == (3 if d == 5 else 0)
                assert sum(n for _, _, _, n in rows) == expected
                work = [w for _, _, costs, _ in rows for w in costs]
                print(module, 'degree', d, 'intervals', len(work), 'peak', max(work),
                      'over target', sum(w > 250_000 for w in work), 'leaves', expected)
            assert not survivors


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
