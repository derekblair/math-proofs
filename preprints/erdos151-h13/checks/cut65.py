"""Two applications of the 19-vertex family at 39 edges.

At order 25 check exact completions and exclude seven compatible spokes.
At order 27 use maximal rows to force more than 37 entries. Reproduce
the Lean data byte for byte, or generate it in an existing directory.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut74 import FAMILY, LEAVES, Modules, blocks, build, canonical_order, combine, literal, stats
from cut74 import source as previous
from forced83 import forced, independent_sets, maximal
from replay74 import Replay

BASES = [*LEAVES, (13, 15)]
CORES = [(20, 44), (19, 37), (19, 38), (19, 39), (18, 30), (18, 31)]


def source(q, c):
    if q != 13:
        return previous(q, c)
    text = (FAMILY/'RamseyPackFourteen.lean').read_text()
    raw = re.search(r'def mask13_15_0 : List ℕ :=\s*\[([\d, ]+)\]', text)[1]
    return {'mask13_15_0': tuple(map(int, raw.split(',')))}


def forced_counts(engine, middle):
    costs = {}
    for g in middle:
        choices = engine.lists(g, 6, 7, -1)
        if choices:
            sets = independent_sets(g, 6)
            assert len(choices) == len(set(choices))
            for rows in choices:
                assert len(rows) == 7 and all(maximal(g, m) for m in rows)
            costs[g] = Counter(forced(rows, sets) for rows in choices)
    total = sum(costs.values(), Counter())
    assert len(costs) == 224 and total == {40: 200, 41: 450, 42: 150}
    print('27 via 19 39 productive', len(costs), 'forced', sorted(total.items()), flush=True)
    return costs


def extend(engine, n, keys, inner=None):
    """One code per tuple, in numeric mask order as traversed by Lean."""
    k, e = (5, 39) if n == 19 else (6, 65)
    parts = {}
    for q, c in keys:
        d = n - 1 - q
        part = {}
        cores = inner if c == 39 else source(q, c).values()
        for g in cores:
            records = []
            for rows in sorted(engine.lists(g, k, d, e-c-d)):
                assert len(rows) == d and sum(x.bit_count() for x in rows) == e-c-d
                assert list(rows) == sorted(rows, key=lambda x: (x.bit_count(), x))
                target, order = canonical_order(build(g, rows))
                assert sorted(order) == list(range(n))
                records.append((rows, target, sum(x << (5*j) for j, x in enumerate(order))))
            part[g] = records
        parts[q, c] = part
    return parts


class Certificates(Modules):
    stem = 'Local65'
    namespace = 'Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next'
    generator = 'cut65.py'
    widths = (20, 8)

    def spokes(self, targets):
        self.stage('Spoke', ['JointCuts'])
        names = {}
        for i, g in enumerate(targets):
            name = f'outer{i}'
            names[g] = name
            self.add([f'def {name} : Good NoSeven :=',
                      f'  ⟨{list(g)}, by unfold NoSeven; decide +kernel⟩', ''])
        return names, self.emit('Spokes', self.finish(), [])

    def inner(self, graphs, outer, dep, part, costs):
        # The 19-vertex graphs are used as both targets and input masks.
        self.stage('Mask', ['JointCuts'])
        for i, g in enumerate(graphs):
            self.add([f'def raw{i} : Graph := {list(g)}'])
        masks = self.emit('Masks', self.finish(), [])
        self.stage('Inner', [masks, dep])
        for i, g in enumerate(graphs):
            self.check(('NoSeven', 6, 5, 21, 25), f'I{i}', f'raw{i}', outer, part[g])
            if i % 32 == 31:
                self.flush()
        checks = self.emit('Checks', self.finish(), [])
        self.stage('Force', [masks])
        for i, g in enumerate(graphs):
            self.add([f'theorem charge{i} : Costly raw{i} 6 7 39 :=',
                      '  Costly.of_all (by decide +kernel)'])
            if i % 24 == 23 or g in costs:
                self.flush()
        force = self.emit('Charges', self.finish(), [])
        self.stage('Value', [checks, force, 'Local75Q19E39All', 'Local66Q19E39All'])
        names = {}
        for i, g in enumerate(graphs):
            name = f'inner{i}'
            self.add([f'def {name} : Good Joint := ⟨raw{i},proofI{i},charge{i},Last.proofQ19E39X{i},Last.Wide.proofQ19E39X{i}⟩'])
            names[g] = name
        return names, self.emit('Values', self.finish(), [])

    def branch(self, q, c, targets, dep, part):
        n, k, e, pred = (19, 5, 39, 'Joint') if q < 16 else (25, 6, 65, 'NoSeven')
        d = n - 1 - q
        t = e - c - d
        tag = f'Q{q}E{c}'
        files = {13: ['PackFourteen'], 18: ['PackLower'], 14: ['PackFourteen'], 15: ['PackFifteen'],
                 19: ['PackFirst' if c == 37 else 'PackNineteen'], 20: ['BudgetCatalogue']}
        self.stage(tag, [dep] + files[q])
        names, proofs = [], []
        for i, (name, g) in enumerate(source(q, c).items()):
            # Spread larger searches over intervals even with no output.
            cuts = {18: 32, 19: 4, 20: 4}.get(q, 1)
            slices = [a*(1 << q)//cuts for a in range(1, cuts)]
            proof = self.check((pred, k, d, t, n), f'{tag}X{i}', name, targets, part[g], slices)
            names.append(name)
            proofs.append(proof)
        assert len(names) == len(part)
        jobs = self.finish()
        spec = f'(Step {pred} {k} {d} {t} {n})'
        chunks = []
        self.stage(tag+'Rows', jobs)
        for i, group in enumerate(blocks(names, 24)):
            label = f'rows{tag}_{i}'
            chunks.append(label)
            args = proofs[24*i:24*(i+1)]
            self.add([f'theorem {label} : Each {spec} {literal(group, 6)} :=',
                      '  ' + ''.join(f'cons {arg} (' for arg in args) + 'nil' + ')'*len(args), ''])
        base = {(14, 20): '[tight14]', (15, 25): '[tight15]',
                (15, 26): 'group15_26'}.get((q, c), f'family{q}_{c}')
        return self.emit(tag+'All', self.finish(),
                         [f'theorem all{tag} : Each {spec} {base} :=',
                          '  '+combine('append', chunks), ''])

    def generate(self, a, b, middle, final, costs):
        outer, dep = self.spokes(final)
        inner, ready = self.inner(middle, outer, dep, b[19, 39], costs)
        imports = [self.branch(q, c, inner, ready, a[q, c]) for q, c in BASES]
        imports += [self.branch(q, c, outer, dep, b[q, c]) for q, c in CORES if c != 39]
        self.emit('All', imports, [])
        assert {p.stem[6:] for p in (self.path or FAMILY).glob('RamseyLocal65*.lean')} == self.files
        assert self.peak <= 200
        print('modules', len(self.files), 'maximum lines', self.peak)
        print('searches by order and kind', sorted(self.count.items()))


def check(engine, path, a, b):
    middle = stats(19, a)
    final = stats(25, b)
    assert len(middle) == 10447 and set(b[19, 39]) == set(middle)
    assert len(final) == 396
    maxima = Counter(engine.spokes(g) for g in final)
    assert maxima == {4: 5, 5: 339, 6: 52}
    print('maximum numbers of compatible rows', sorted(maxima.items()))
    costs = forced_counts(engine, middle)
    Certificates(path).generate(a, b, middle, final, costs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checker', type=Path)
    parser.add_argument('--write', type=Path)
    args = parser.parse_args()
    with Replay(args.checker) as engine:
        a = extend(engine, 19, BASES)
        middle = sorted({g for part in a.values() for rows in part.values() for _, g, _ in rows})
        b = extend(engine, 25, CORES, middle)
        check(engine, args.write, a, b)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
