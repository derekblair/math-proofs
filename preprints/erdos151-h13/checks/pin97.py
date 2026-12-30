"""Price the four small positive packings of §813.

Use positive97.py first to check the tables and embedding data. Without
arguments verify the integer inequalities and the reduced packings.
Use --case I to emit the corresponding Lean replay on standard output.
"""
import argparse
from ast import literal_eval
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from positive97 import FAMILY, NS, avoiding, independent_sets, maximal, pack


def literal(source, label):
    text = source.split(f'def {label} : List ℕ :=', 1)[1]
    return literal_eval(text[:text.index(']')+1].strip())


def run(i, data):
    source = (FAMILY / 'RamseyPositive97.lean').read_text()
    g = literal(source, f'graph{i}')
    expected = [literal(source, f'rows{i}_0')]
    keep = expected[0]
    if i == 2:
        bad = literal((FAMILY / 'RamseyReduce97.lean').read_text(), 'rejected')
        expected.insert(0, bad)
        keep = literal((FAMILY / 'RamseyShortlist97.lean').read_text(), 'keep2')
        assert keep == sorted(set(bad + expected[1])) and len(keep) == 9
    sets = independent_sets(g, 7)
    sevens = set(sets[7])
    b, c, ps = data
    assert all(a in sevens and type(w) is int and w > 0 for a, w in ps)
    assert len(set(a for a, w in ps)) == len(ps)
    total = sum(w for _, w in ps)
    price = {r: sum(w for a, w in ps if not a & r)
             for group in sets for r in group if maximal(g, r)}
    assert b == min(price.values()) and c == min(p for r, p in price.items() if r not in keep)
    assert total < 7*b + c
    assert sorted(r for r, p in price.items() if 7*b + p <= total) == keep
    tags = list(avoiding(keep, sets[7], 25))
    assert all(tags)
    assert [[keep[j] for j in ids] for ids in pack(tags, 8)] == expected
    print(i, 'prices, total, minimum, outside, gap, retained, lists',
          len(ps), total, b, c, 7*b+c-total, len(keep), len(expected), file=sys.stderr)
    return b, ps


def replay(i, b, ps):
    name = 'keep2' if i == 2 else f'rows{i}_0'
    print('import MathProofs.Erdos151.RamseyNarrow97\n')
    print(f'namespace {NS}\nopen Weight97\n')
    print('set_option maxRecDepth 131072\nset_option maxHeartbeats 800000000\nset_option Elab.async false\n')
    print(f'def charge{i} : Prices :=')
    entries = [f'({a},7,{w})' for a, w in ps]
    print('  [' + ',\n   '.join(', '.join(entries[j:j+4]) for j in range(0, len(entries), 4)) + ']\n')
    print(f'theorem valid{i} : valid7 graph{i} charge{i} = true := by decide +kernel\n')
    print(f'theorem bound{i} : restrict7 graph{i} {name} charge{i} {b} = true := by decide +kernel\n')
    print(f'theorem covered{i} : Covered graph{i} := by')
    print(f'  refine ⟨(graph{i},lists{i}),by decide,rfl,?_⟩')
    print('  intro xs m')
    print(f'  have h := narrow7 valid{i} bound{i} m')
    print(f'  rw [short{i}] at h')
    if i == 2:
        print('  rcases List.mem_cons.mp h with rfl|j')
        print('  · exact .inr ⟨rfl,rfl⟩')
        print('  exact .inl j')
    else:
        print('  exact .inl h')
    print(f'\nend {NS}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--case', type=int, choices=range(1, 5))
    choice = p.parse_args().case
    data = json.loads((HERE / 'pin97.json').read_text())
    assert len(data) == 4
    for i, entry in enumerate(data, 1):
        if not choice or choice == i:
            result = run(i, entry)
            if choice:
                replay(i, *result)
