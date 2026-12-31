"""Generate or compare the 14/23 cover for the 19/40 stage.

The slope-two line works without assuming minimality of the chosen root.
The 1,588 target tables use the order of number94.hpp. Each list of local
indices is a subset of the larger family by construction in Lean.
"""
import argparse
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut74 import Modules, blocks, stats
from cut_families import FAMILY, NS, select
from cut_replay import search
from decode74 import decode
from floor_extensions import extensions, graphs, valid, vertices
from packed_cuts import classify, prior
from packed_replay import check

SPACE = NS + '.PackedCuts.Local.Last.Seed100'
LINE, CUTS = select(5, 14, 23, 2)
assert LINE == 40 and CUTS == [(11, 15), (11, 16), (11, 17), (10, 10),
                              (10, 11), (10, 12), (10, 13), (9, 7)]


def number(g):
    """Neighbor-color counts in base eight. Here the largest shift is 39."""
    assert len(g) == 14 and all(x.bit_count() <= 5 for x in g)
    adj = [tuple(vertices(x)) for x in g]

    def visit(colors, parts):
        while True:
            weights = [1 << (3*i) for i in colors]
            keys = [(colors[i], sum(weights[j] for j in a)) for i, a in enumerate(adj)]
            ranks = {key: j for j, key in enumerate(sorted(set(keys)))}
            colors = [ranks[x] for x in keys]
            if len(ranks) == 14:
                order = sorted(range(14), key=colors.__getitem__)
                return (tuple(sum(1 << colors[j] for j in adj[i]) for i in order),
                        sum(x << (5*j) for j, x in enumerate(order)))
            if len(ranks) == parts:
                break
            parts = len(ranks)
        _, cell = min((n, i) for i, n in Counter(colors).items() if n > 1)
        return min(visit(colors[:x] + [parts] + colors[x+1:], parts+1)
                   for x, i in enumerate(colors) if i == cell)

    return visit([0]*14, 1)


def smaller(out):
    known = prior()
    known[8, 10] = '[tight8]', 'known8', {graphs(3, 8, 10)[0]: 'tight8'}
    for k, n, e in [(3, 6, 3), (4, 9, 7), (4, 10, 11), (4, 10, 12)]:
        tag = f'{n}_{e}'
        known[n, e] = ('family'+tag, 'covered'+tag,
                       {g: f'mask{tag}_{i}' for i, g in enumerate(graphs(k, n, e))})
    lines = []
    totals = Counter()
    for step in [(3, 6, 4, 1, 1), (4, 10, 13, 4, 32), (4, 11, 17, 4, 19)]:
        classify(lines, known, totals, *step, split=False)
    assert totals == {3: 4, 4: 803}
    out.namespace = NS + '.PackedCuts'
    out.emit('Small', ['PackLower'], lines)
    out.namespace = SPACE
    return known


def collect(known):
    parts, bases = {}, {}
    for q, c in CUTS:
        d = 13-q
        t = 23-c-d
        part = parts[q, c] = {}
        for i, (g, name) in enumerate(known[q, c][2].items()):
            records = []
            for src in extensions(g, 5, d, t, 0):
                rows = tuple(m & ((1 << q)-1) for m in src[q:-1])
                target, order = number(src)
                records.append((rows, target, order))
            part[g] = sorted(records)
            # A separate recursion uses the independence number of every subset.
            assert [r[0] for r in part[g]] == sorted(search(g, 4, d, t))
            bases[f'Q{q}E{c}X{i}'] = f'Target 4 {d} {t} 14 {name}', g
    targets = stats(14, parts)
    assert len(targets) == 1588 and all(valid(g, 5, 23) for g in targets)
    assert len(bases) == 72
    return parts, bases, targets


def catalogue(targets):
    lines = ['def pages : List Family := [']
    entries = ['  [' + ',\n   '.join(str(list(g)) for g in page) + ']'
               for page in blocks(targets, 32)]
    lines.extend([',\n'.join(entries) + ']', '', '''def table (i : ℕ) : Graph :=
  (pages.getD (i / 32) []).getD (i % 32) []

def family14_23 : Family := (List.range 1588).map table

def Target (g : Graph) : Prop := g ∈ family14_23

def seed (i : ℕ) : Good Target := by
  refine ⟨table (i % 1588), ?_⟩
  unfold Target family14_23
  exact List.mem_map.mpr ⟨i % 1588, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩

theorem prepend {g : Graph} {gs : Family} {d t : ℕ}
    (first : Step Target 4 d t 14 g)
    (rest : Verified gs 4 d t 14 family14_23) :
    Verified (g :: gs) 4 d t 14 family14_23 := by
  intro a i
  rcases List.mem_cons.mp i with rfl|j
  · exact first
  exact rest a j
'''])
    return lines


class Seeds(Modules):
    stem = 'Seed100'
    generator = 'seed100.py'
    radix = 1 << 21

    def add(self, lines):
        if len(self.buffer) + len(lines) > 1400:
            self.flush()
        self.buffer.extend(lines)

    def generate(self, known, parts, targets):
        dep = self.emit('Tables', ['Seed100Small', 'TwoMasks'], catalogue(targets))
        ids = {g: f'seed {i}' for i, g in enumerate(targets)}
        self.stage('Block', [dep])
        lines = []
        for q, c in CUTS:
            tag = f'Q{q}E{c}'
            base, proof, names = known[q, c]
            d = 13-q
            t = 23-d-c
            checks = [self.check(('Target', 4, d, t, 14), f'{tag}X{i}', name, ids,
                                 parts[q, c][g]) for i, (g, name) in enumerate(names.items())]
            lines += [f'theorem checked{tag} : Verified {base} 4 {d} {t} 14 family14_23 :=']
            lines += [f'  prepend {ck} (' for ck in checks]
            lines += ['  Verified.nil' + ')'*len(checks), '',
                      f'theorem via{tag} {{V : Type*}} [Fintype V] :',
                      f'    Branch V 5 14 23 {d} {c} family14_23 :=',
                      f'  branch {proof} checked{tag} rfl rfl', '']
        pairs = ','.join(f'({13-q},{c})' for q, c in CUTS)
        lines += ['theorem covered14_23 {V : Type*} [Fintype V] : Known V 5 14 23 family14_23 := by',
                  f'  refine assemble (k := 4) 2 {LINE} [{pairs}] (by decide) (by decide)',
                  '    (by decide +kernel) ?_', '  intro z mem',
                  '  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem',
                  '  rcases mem with '+'|'.join('rfl' for _ in CUTS)]
        lines += [f'  · exact viaQ{q}E{c}' for q, c in CUTS]
        self.emit('', self.finish(), lines + [''])


def replay(out, known, parts, bases, targets):
    """Read back the slot data. Check every entry against the independent tuples."""
    root = out.path or FAMILY
    assert {p.stem[6:] for p in root.glob('RamseySeed100*.lean')
            if p.stem != 'RamseySeed100Bridge'} == out.files
    raw = (root/'RamseySeed100Tables.lean').read_text()
    pages = literal_eval(raw.split('def pages : List Family := ')[1].split('def table')[0].strip())
    assert len(pages) == 50 and sum(map(len, pages)) == 1588
    assert [tuple(pages[i//32][i%32]) for i in range(1588)] == targets
    small = '\n'.join((root/f'Ramsey{stem}.lean').read_text() if stem == 'Seed100Small'
                      else (FAMILY/f'Ramsey{stem}.lean').read_text()
                      for stem in ['TightOrders', 'CutSmall', 'PackSmall', 'PackLower', 'Seed100Small'])
    masks = {name: tuple(map(int, digits.split(','))) for name, digits in re.findall(
        r'def ((?:graph|mask|tight)[\d_]+) : List ℕ :=\s*\[([\d, ]+)\]', small)}
    for key in CUTS:
        assert all(masks[name] == g for g, name in known[key][2].items())
    raw = (root/'RamseySeed100Small.lean').read_text()
    templates = {name: [masks[item.strip()] for item in names.split(',')]
                 for name, names in re.findall(r'def (family[\d_]+) : Family :=\s*\[([^\]]+)\]', raw)}
    codes = {name: list(map(int, digits.split(','))) for name, digits in re.findall(
        r'def (codes[\d_]+) : List ℕ :=\s*\[([\d,\s]+)\]', raw)}
    count = 0
    for name, k, d, t, n, family, tag in re.findall(
            r': verify (\w+) (\d+) (\d+) (\d+) (\d+) (\w+) (\w+) = true', raw):
        g = masks[name]
        for rows, code in zip(sorted(search(g, int(k), int(d), int(t))), codes.pop(tag), strict=True):
            check(g, rows, int(n), templates[family], code)
            count += 1
    assert not codes and count == 807
    text = '\n'.join(p.read_text() for p in sorted(root.glob('RamseySeed100Block*.lean')))
    counts, intervals, _, peak = decode(text, bases, {f'seed {i}': g for i, g in enumerate(targets)},
                                        out.radix)
    assert counts == {14: 45917} and peak <= 100
    for tag, spec, local, digits in re.findall(
            r'theorem (?:proof|part)(Q\w+?)(?:_\d+)? : (?:Step|Band) (Target [^\n]+) := by\s+'
            r'apply (?:full|band \(d := \d+\)) \[([^\]]*)\]\s+\[([\d,\s]*)\]', text):
        q, c, i = map(int, re.fullmatch(r'Q(\d+)E(\d+)X(\d+)', tag).groups())
        g = bases[tag][1]
        records = parts[q, c][g]
        assert list(known[q, c][2])[i] == g
        base = bases[tag][0]
        lo, hi = (map(int, spec[len(base):].split()) if spec != base else (0, 0))
        band = [rows for rows, _, _ in records if lo <= out.radix*rows[0]+rows[1]
                and (not hi or out.radix*rows[0]+rows[1] < hi)]
        tables = [targets[int(x.strip().removeprefix('seed '))] for x in local.split(',') if x.strip()]
        for rows, code in zip(band, map(int, digits.split(',')) if digits else (), strict=True):
            check(g, rows, 14, tables, code)
            count += 1
    assert count == 807+45917
    digest = sha256(''.join(' '.join(map(str, g))+' \n' for g in targets).encode()).hexdigest()
    # The slope-eight 14/23 stage of restore94 --cores, including its final spaces.
    assert digest == '5bf0b660e935b0fa03d86d471a10d936eb0a283411a31fb47b24a187b0101642'
    print('modules', len(out.files), 'small maps', 807, 'split inputs', len(intervals),
          'bands', sum(map(len, intervals.values())), 'largest list', peak)
    print('14/23 ordered tables', len(targets), 'sha256', digest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='existing output directory')
    args = parser.parse_args()
    out = Seeds(args.write)
    known = smaller(out)
    parts, bases, targets = collect(known)
    out.generate(known, parts, targets)
    replay(out, known, parts, bases, targets)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
