"""Check the 66-edge cuts, using the 19-vertex numberings of cut65.

Pass the executable built from replay74.cpp. --write emits the modules
in an existing directory. By default compare the whole family in place.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut75 import Certificates as Bands, FAMILY, build, canonical_order, inputs, stats
from replay74 import Replay

BASES = [(14, 20), (14, 21), (13, 15), (13, 16)]
CORES = [(20, 44), (19, 37), (19, 38), (19, 39), (18, 30), (18, 31), (18, 32)]
SPECIAL = (17041440, 4227592, 1066000, 2228482, 8454276, 532545, 4229408, 535568,
           17039944, 8455426, 2228868, 1065153, 33030144, 7356576, 25700356, 26476610,
           19530256, 13698056, 6848769, 348320, 178180, 341000, 405570, 184848, 119041)


def source(q, c):
    if (q, c) != (13, 16):
        return inputs(q, c)
    text = (FAMILY/'RamseyPackLower.lean').read_text()
    data = re.findall(r'def (mask13_16_\d+) : List ℕ := \[([\d, ]+)\]', text)
    assert len(data) == 4
    return {key: tuple(map(int, raw.split(','))) for key, raw in data}


def extend(engine, keys, middle=None):
    n, e, k = (18, 32, 5) if middle is None else (25, 66, 6)
    parts = {}
    for q, c in keys:
        d = n-1-q
        part = {}
        for g in middle if c == 32 else source(q, c).values():
            records = []
            for rows in sorted(engine.lists(g, k, d, e-c-d)):
                assert len(rows) == d and sum(x.bit_count() for x in rows) == e-c-d
                assert list(rows) == sorted(rows, key=lambda x: (x.bit_count(), x))
                target, order = canonical_order(build(g, rows))
                assert sorted(order) == list(range(n))
                records.append((rows, target, sum(x << (5*j) for j, x in enumerate(order))))
            part[g] = records
        parts[q, c] = part
        print('completed', q, c, flush=True)
    return parts


def profile(engine, graphs):
    values = {}
    for g in graphs:
        [(loop, best)] = engine._run(g, 7, 8, 0)
        values[g] = loop, best
    counts = Counter(values.values())
    assert counts == {(0, 4): 60, (0, 5): 17591, (0, 6): 3764, (0, 7): 13,
                      (1, 7): 64, (0, 8): 1}
    assert values[SPECIAL] == (0, 8)
    print('maxima by loop flag and size', sorted(counts.items()), flush=True)
    return values


class Certificates(Bands):
    stem = 'Local66'
    namespace = Bands.namespace + '.Wide'
    generator = 'cut66.py'

    def spokes(self, graphs, values):
        self.stage('Spoke', ['Union66'])
        names = {}
        for i, g in enumerate(graphs):
            loop, best = values[g]
            if g == SPECIAL:
                check = '.inr (.inr rfl)'
            else:
                assert best < 8
                check = '.inr (.inl (by decide +kernel))' if loop else '.inl (by decide +kernel)'
            name = f'table{i}'
            names[g] = name
            self.add([f'def {name} : Good Test66 :=', f'  ⟨{list(g)}, {check}⟩', ''])
            if i % 20 == 19:
                self.flush()
        return names, self.emit('Spokes', self.finish(), [])

    def inner(self, middle, targets, dep, part):
        self.stage('Mask', ['Union66'])
        for i, g in enumerate(middle):
            self.add([f'def base{i} : Graph := {list(g)}'])
        masks = self.emit('Masks', self.finish(), [])
        self.stage('Inner', [masks, dep, 'TwoMasks'])
        for i, g in enumerate(middle):
            self.check(('Test66', 6, 6, 28, 25), f'I{i}', f'base{i}', targets,
                       part[g], [j*(1 << 18)//16 for j in range(1, 16)])
        ready = self.emit('Checks', self.finish(), [])
        self.stage('Value', [ready])
        names = {}
        for i, g in enumerate(middle):
            names[g] = f'inner{i}'
            self.add([f'def inner{i} : Good To25 := ⟨base{i},proofI{i}⟩'])
        return names, self.emit('Values', self.finish(), [])

    def generate(self, a, b, middle, final, values):
        assert len(middle) == 382 and len(final) == 21493
        assert sum(len(xs) for part in a.values() for xs in part.values()) == 19093
        assert sum(len(xs) for part in b.values() for xs in part.values()) == 308955
        targets, dep = self.spokes(final, values)
        small, ready = self.inner(middle, targets, dep, b[18, 32])
        files = {(14, 20): 'PackFourteen', (14, 21): 'PackFourteen',
                 (13, 15): 'PackFourteen', (13, 16): 'PackLower',
                 (20, 44): 'BudgetCatalogue', (19, 37): 'PackFirst',
                 (19, 38): 'PackNineteen', (18, 30): 'PackLower', (18, 31): 'PackLower'}
        imports = []
        for (q, c), file in files.items():
            gs, module, part, n, k, e, prop = (
                (small, ready, a, 18, 5, 32, 'To25') if q < 16 else
                (targets, dep, b, 25, 6, 66, 'Test66'))
            cuts = {20: 4, 19: 4, 18: 32}.get(q, 1)
            imports.append(self.known_branch(q, c, gs, module, part[q, c], n, k, e, prop,
                                             [file, 'TwoMasks'], source(q, c), cuts))
        self.stage('Q19E39', [dep, 'Local65Masks', 'TwoMasks'])
        for i, (name, g) in enumerate(inputs(19, 39).items()):
            self.check(('Test66', 6, 5, 22, 25), f'Q19E39X{i}', name, targets, b[19, 39][g])
            if i % 24 == 23:
                self.flush()
        imports.append(self.emit('Q19E39All', self.finish(), []))
        self.emit('All', imports, [])
        assert {p.stem[6:] for p in (self.path or FAMILY).glob('RamseyLocal66*.lean')} == self.files
        assert self.peak <= 200
        print('modules', len(self.files), 'maximum lines', self.peak)
        print('searches by order and kind', sorted(self.count.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checker', type=Path)
    parser.add_argument('--write', type=Path)
    args = parser.parse_args()
    with Replay(args.checker) as engine:
        a = extend(engine, BASES)
        middle = stats(18, a)
        b = extend(engine, CORES, middle)
        final = stats(25, b)
        Certificates(args.write).generate(a, b, middle, final, profile(engine, final))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
