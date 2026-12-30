"""Eliminate maximal rows from the five 25/67 layouts.

Rows are compatible when no independent seven misses both. At a removal,
at most six sevens cover all remaining compatible partners by misses.
Seven partners in a packing would therefore have a repeated miss.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets, valid
from pin97 import FAMILY, literal
from seven66 import avoiding, maximal, pack


def graph(i):
    return literal((FAMILY / 'RamseyPositive97.lean').read_text(), f'graph{i}')


def expected(i):
    source = (FAMILY / 'RamseyPositive97.lean').read_text()
    lists = [literal(source, f'rows{i}_{j}') for j in range(4 if i == 0 else 1)]
    if i == 2:
        lists.append(literal((FAMILY / 'RamseyReduce97.lean').read_text(), 'rejected'))
    return sorted(lists)


def generate(i):
    """Return sorted sevens, (removed row, zero-based seven indices) steps and sorted survivors."""
    g = graph(i)
    sets = independent_sets(g, 7)
    tests = sorted(sets[7])
    rows = sorted(r for ss in sets for r in ss if maximal(g, r))
    keep = sorted({r for xs in expected(i) for r in xs})
    tags = list(avoiding(rows, tests, len(g)))
    misses = list(avoiding(tests, rows, len(g)))
    partners = [sum(1 << j for j, t in enumerate(tags) if not t & s) for s in tags]
    todo = {j for j, r in enumerate(rows) if r not in keep}
    live = (1 << len(rows)) - 1
    failed = {}
    steps = []
    while todo:
        # Break ties on degree by increasing row mask. Retry a failed
        # candidate only after its set of compatible partners changes.
        for j in sorted(todo, key=lambda k: ((partners[k] & live).bit_count(), rows[k])):
            rest = partners[j] & live
            if failed.get(j) == rest:
                continue
            chosen = []
            while rest and len(chosen) < 6:
                # max returns the first, hence smallest, seven on ties.
                k = max(range(len(tests)), key=lambda p: (misses[p] & rest).bit_count())
                chosen.append(k)
                rest &= ~misses[k]
            if rest:
                failed[j] = partners[j] & live
                continue
            steps.append((rows[j], chosen))
            live ^= 1 << j
            todo.remove(j)
            break
        else:
            raise ValueError(f'layout {i} stalled with {len(todo)} rows to eliminate')
    return tests, steps, keep


def verify(i, tests, steps, keep):
    """Recompute signatures directly and check every removal and every surviving packing."""
    g = graph(i)
    assert len(g) == 25 and valid(g, 7, 67)
    sets = independent_sets(g, 7)
    assert tests == sorted(sets[7])
    live = {r: sum(1 << k for k, t in enumerate(tests) if not t & r)
            for ss in sets for r in ss if maximal(g, r)}
    assert all(live.values())  # A repeated row would miss a common seven.
    for row, chosen in steps:
        assert row in live and len(set(chosen)) == len(chosen) <= 6
        assert all(type(k) is int and 0 <= k < len(tests) and tests[k] & row for k in chosen)
        tag = live.pop(row)
        assert all(tag & t or any(not tests[k] & r for k in chosen) for r, t in live.items())
    assert keep == sorted(live)
    lists = sorted([keep[j] for j in ids] for ids in pack([live[r] for r in keep], 8))
    assert lists == expected(i)
    return lists


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=int, choices=range(5))
    case = parser.parse_args().case
    for i in range(5) if case is None else [case]:
        tests, steps, keep = generate(i)
        lists = verify(i, tests, steps, keep)
        print(i, 'sevens, rows, removed, witnesses, retained, lists',
              len(tests), len(steps) + len(keep), len(steps), sum(len(c) for _, c in steps),
              len(keep), len(lists))
