"""Check 75 edges on 26 vertices, using both earlier inner covers.

The executable is built from replay74.cpp. With --write, emit the Lean
certificates in an existing directory. The default verifies every byte.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut65 import FAMILY, Modules, build, canonical_order, source, stats
from replay74 import Replay

WINDOW = [(21, 51), (20, 44), (20, 45), (20, 46), (19, 37), (19, 38), (19, 39), (18, 30)]
INNER = {20: (74, 10119, ''), 19: (65, 10447, 'Next.')}


def inputs(q, c):
    if (q, c) not in ((20, 46), (19, 39)):
        return source(q, c)
    stage, count, prefix = INNER[q]
    graphs = {}
    for path in sorted(FAMILY.glob(f'RamseyLocal{stage}Mask[0-9]*.lean')):
        for ix, raw in re.findall(r'def raw(\d+) : Graph := \[([\d, ]+)\]', path.read_text()):
            g = tuple(map(int, raw.split(',')))
            assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
            assert int(ix) == len(graphs)
            graphs[f'{prefix}raw{ix}'] = g
    assert len(set(graphs.values())) == len(graphs) == count
    return graphs


def branch(engine, q, c):
    d = 25 - q
    t = 75 - c - d
    part = {}
    for g in inputs(q, c).values():
        records = []
        for rows in sorted(engine.lists(g, 6, d, t)):
            assert len(rows) == d and sum(x.bit_count() for x in rows) == t
            assert list(rows) == sorted(rows, key=lambda x: (x.bit_count(), x))
            target, order = canonical_order(build(g, rows))
            assert sorted(order) == list(range(26))
            records.append((rows, target, sum(x << (5*j) for j, x in enumerate(order))))
        part[g] = records
    return part


def ranked(parts):
    """Finish one branch before assigning indices to its new tables."""
    seen = {}
    for part in parts.values():
        for g in sorted({a for records in part.values() for _, a, _ in records}):
            seen[g] = None
    return list(seen)


class Certificates(Modules):
    stem = 'Local75'
    namespace = 'Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last'
    generator = 'cut75.py'
    widths = (16, 6)
    radix = 1 << 21

    def spokes(self, targets):
        self.stage('Spoke', ['TwoMasks'])
        names = {}
        for i, g in enumerate(targets):
            name = f'table{i}'
            names[g] = name
            self.add([f'def {name} : Good Next.NoSeven :=',
                      f'  ⟨{list(g)}, by unfold Next.NoSeven; decide +kernel⟩', ''])
            if i % 20 == 19:
                self.flush()
        return names, self.emit('Spokes', self.finish(), [])

    def window(self, q, c, targets, dep, part):
        # Use the old masks directly. Their original numberings now
        # carry the new property as a further conjunct.
        if c not in (39, 46):
            files = {(21, 51): 'BudgetCatalogue', (20, 44): 'BudgetCatalogue',
                     (20, 45): 'PackTwenty', (19, 37): 'PackFirst',
                     (19, 38): 'PackNineteen', (18, 30): 'PackLower'}
            return self.known_branch(q, c, targets, dep, part, 26, 6, 75, 'Next.NoSeven',
                                     [files[q, c]], inputs(q, c), {18: 32, 19: 16, 20: 4, 21: 4}[q])
        tag = f'Q{q}E{c}'
        self.stage(tag, [dep, f'Local{INNER[q][0]}Masks'])
        d = 25 - q
        for i, (name, g) in enumerate(inputs(q, c).items()):
            self.check(('Next.NoSeven', 6, d, 75-c-d, 26), f'{tag}X{i}', name, targets, part[g])
            if i % 24 == 23:
                self.flush()
        return self.emit(tag+'All', self.finish(), [])

    def generate(self, parts, graphs):
        assert len(graphs) == 23409
        assert sum(map(len, parts.values())) == 21493
        assert sum(len(xs) for part in parts.values() for xs in part.values()) == 297378
        targets, dep = self.spokes(graphs)
        imports = [self.window(q, c, targets, dep, parts[q, c]) for q, c in WINDOW]
        self.emit('All', imports, [])
        assert {p.stem[6:] for p in (self.path or FAMILY).glob('RamseyLocal75*.lean')} == self.files
        assert self.peak <= 200
        print('modules', len(self.files), 'maximum lines', self.peak)
        print('searches by order and kind', sorted(self.count.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checker', type=Path)
    parser.add_argument('--write', type=Path)
    args = parser.parse_args()
    with Replay(args.checker) as engine:
        parts = {}
        for q, c in WINDOW:
            parts[q, c] = branch(engine, q, c)
            print('completed', q, c, flush=True)
        graphs = ranked(parts)
        assert sorted(graphs) == stats(26, parts)
        maxima = Counter(engine.spokes(g) for g in graphs)
        assert maxima == {4: 17484, 5: 5924, 6: 1}
        print('maximum numbers of compatible rows', sorted(maxima.items()), flush=True)
        Certificates(args.write).generate(parts, graphs)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
