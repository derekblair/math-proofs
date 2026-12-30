"""Exact integer audit and Lean replay of the weighted exclusions.

A record gives d, the zero-based table number, C, B, one weight per
independent six in increasing mask order, then sparse (five,weight) pairs.
The same d=6 record is used at d=7. No solver is needed for verification.
"""
import argparse
from ast import literal_eval
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from budget_rows import load, FAMILY, NS
from floor_extensions import independent_sets

LEFT = {0, 2, 4, 5, 6, 7, 8, 9, 10, 19, 42, 43, 44}
JOBS = {4: (20, 45, 15), 5: (19, 38, 21), 6: (20, 45, 31), 7: (20, 45, 40)}


def check(groups, d, scale, floor, prices, budget=None):
    assert type(scale) is int and scale > 0 and type(floor) is int
    assert all(type(w) is int and w > 0 and type(a) is int for a, w in prices)
    # Membership in the indicated independent sets is checked by the caller.
    charge = sum((7-a.bit_count()) * w for a, w in prices)
    low = min(scale*s + sum(w for a, w in prices if not a & x)
              for s, rows in enumerate(groups) for x in rows)
    assert low == floor, (low, floor)
    if d == 6 and budget is None:
        assert low >= 9*scale and charge < 23*scale
        assert 7*low > 40*scale + charge
    assert d*low > (budget if budget is not None else JOBS[d][2])*scale + charge
    return charge


def slope():
    src = (FAMILY / 'RamseySlope97.lean').read_text()
    g = next(iter(load(18, 30).values()))
    assert tuple(literal_eval(src.split('def table : List ℕ :=')[1].split('\n\n')[0].strip())) == g
    triples = literal_eval(src.split('def prices : Prices :=')[1].split('\n\n')[0].strip())
    groups = independent_sets(g, 6)
    assert len(triples) == 114 and all(s == 6 and a in groups[6] for a, s, _ in triples)
    prices = [(a, w) for a, _, w in triples]
    assert check(groups, 6, 33, 252, prices, 28) == 582
    print('18/30 rows', sum(map(len, groups)), 'scale 33 minimum 252 allowance 582 gap 6')


def cases(select=None):
    data = json.loads((HERE / 'weights97.json').read_text())
    keys = [(d, i) for d, i, *_ in data]
    graphs = {q: list(load(q, c).items()) for q, c in ((19, 38), (20, 45))}
    assert keys == [(d, i) for d in (5, 4, 6)
                          for i in range(len(graphs[JOBS[d][0]])) if d != 5 or i not in LEFT]
    for d, i, scale, floor, sixes, fives in data:
        if select and (d, i) != select:
            continue
        q, c, _ = JOBS[d]
        name, graph = graphs[q][i]
        assert name == f'mask{q}_{c}_{i}'
        groups = independent_sets(graph, 6)
        assert all(type(w) is int and w >= 0 for w in sixes)
        assert all(a in groups[5] for a, w in fives)
        assert len(set(a for a, _ in fives)) == len(fives)
        prices = [(a, w) for a, w in zip(sorted(groups[6]), sixes, strict=True) if w]
        prices.extend(fives)
        check(groups, d, scale, floor, prices)
        yield d, i, name, scale, floor, prices


def replay(case):
    d, i, name, scale, floor, prices = case
    q, c, t = JOBS[d]
    code = 'Nineteen' if q == 19 else 'Twenty'
    label = f'p{d}_{i}'
    print(f'import MathProofs.Erdos151.RamseyPack{code}')
    print('import MathProofs.Erdos151.RamseyWeighted97\n')
    print(f'namespace {NS}.PackedCuts.WeightCases97\nopen Weight97\n')
    print('set_option maxRecDepth 65536\nset_option maxHeartbeats 800000000\nset_option Elab.async false\n')
    print(f'def {label} : Prices :=')
    entries = [f'({a},{a.bit_count()},{w})' for a, w in prices]
    print('  [' + ',\n   '.join(', '.join(entries[j:j+5]) for j in range(0, len(entries), 5)) + ']\n')
    print(f'theorem valid_{label} : validPrices {name} {label} = true := by decide +kernel\n')
    print(f'theorem low_{label} : lower {name} {label} {scale} {floor} = true := by decide +kernel\n')
    for degree in ([6, 7] if d == 6 else [d]):
        print(f'theorem empty_{degree}_{i} : survivors {name} 6 {degree} {JOBS[degree][2]} false = [] :=')
        print(f'  Weight97.empty valid_{label} low_{label} (by decide +kernel)\n')
    print(f'end {NS}.PackedCuts.WeightCases97')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=int, nargs=2, metavar=('DEGREE', 'INDEX'))
    args = parser.parse_args()
    if args.case:
        d, i = args.case
        result = list(cases((6 if d == 7 else d, i)))
        if not result:
            parser.error('no such direct certificate')
        replay(result[0])
        return
    slope()
    stats = Counter()
    for d, _, _, _, _, prices in cases():
        stats[d, min(a.bit_count() for a, _ in prices)] += 1
    assert stats == {(4, 6): 444, (4, 5): 35, (5, 6): 386, (5, 5): 18,
                     (6, 6): 468, (6, 5): 11}
    for d in (5, 4, 6):
        print('degrees', '6 and 7' if d == 6 else d, 'sixes alone', stats[d, 6], 'mixed', stats[d, 5])
    print('19/38 outside direct certificates', sorted(LEFT))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
