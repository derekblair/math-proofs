"""Replay the 19-vertex, 38-edge cores of the order-27, 83-edge cut.

Inspect every tuple of seven enlarged rows passing the pair tests. Check
the remaining tests and count forced points in the original rows. Compare
the generated Lean modules in memory by default. Use --write with an
existing directory to emit the RamseyForced83 modules there.
"""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_rows import FAMILY, NS, load
from cut_witnesses import intervals, join_parts
from floor_extensions import independent_sets, vertices
from seven_extensions import maximal

PACKED = NS + '.PackedCuts'
LIMIT = 220_000
BATCH = 50


def follows(masks, tests):
    """With zero charges, sort numerically. No repeat if every tag is nonzero."""
    tags = [sum(1 << i for i, s in enumerate(tests) if not s & row) for row in masks]
    assert all(tags)
    return [sum(1 << j for j in range(i+1, len(masks)) if not tag & tags[j])
            for i, tag in enumerate(tags)]


def screen(masks, sets):
    """Exclude a row meeting all sixes before enumerating the other rows.

    Given this row, the remaining six rows must have pairwise disjoint
    signatures on the sixes and on every five missed by the given row.
    Include the given row itself in this test of the remaining choices.
    """
    special = [m for m in masks if all(m & s for s in sets[6])]
    if not special:
        return 0, 0
    row, = special
    tails = follows(masks, sets[6] + [s for s in sets[5] if not s & row])

    @lru_cache(None)
    def exclude(pool, left):
        assert left > 0
        width = pool.bit_count()
        count = width*(width-1)//2
        for i in vertices(pool):
            count += exclude(pool & tails[i], left-1)
        return count

    work = exclude((1 << len(masks))-1, 6)
    exclude.cache_clear()
    return row, work


def forced(xs, sets):
    """A tight test forces the sole point of each singleton intersection."""
    need = [0]*7
    for size in range(6, 0, -1):
        for s in sets[size]:
            meets = [s & x for x in xs]
            total = size + meets.count(0)
            if total > 7:
                return None
            if total == 7:
                for i, bits in enumerate(meets):
                    if bits.bit_count() == 1:
                        need[i] |= bits
    return sum(m.bit_count() for m in need)


def certificate(i, name, graph, stats):
    sets = independent_sets(graph, 6)
    assert all(maximal(graph, m) for m in sets[6])
    masks = sorted(m for group in sets for m in group if maximal(graph, m))
    row, work = screen(masks, sets)
    decisions = []
    if row:
        stats['screens'] += 1
        stats['screen work'] += work
        stats['peak screen'] = max(stats['peak screen'], work)
        masks.remove(row)
        decisions.append([f'theorem guard83_{i} : extraCheck {name} {row} = true :=',
                          '  by decide +kernel', ''])
    tails = follows(masks, sets[6])

    @lru_cache(None)
    def visit(pool, left):
        if left == 0:
            return 0, [()]
        width = pool.bit_count()
        cost, leaves = width*width, []
        for j in vertices(pool):
            value, suffixes = visit(pool & tails[j], left-1)
            cost += value
            if suffixes:
                leaves.extend((masks[j],) + ys for ys in suffixes)
        return cost, leaves

    pool = (1 << len(masks))-1
    total, leaves = visit(pool, 7)
    stats['comparisons'] += total
    stats['tuples'] += len(leaves)
    counts = Counter(forced(xs, sets) for xs in leaves)
    counts.pop(None, None)
    assert all(38 < n <= 42 for n in counts), (name, counts)
    assert len(set(leaves)) == len(leaves)

    def split(pool, stack, extra):
        """Bound repeated outer passes plus the cost below this interval."""
        left = 7-len(stack)
        counts, groups, onward = {}, {}, {}
        for j in vertices(pool):
            m = masks[j]
            onward[m] = pool & tails[j]
            cost, records = visit(onward[m], left-1)
            counts[m] = pool.bit_count() + cost
            groups[m] = records
        parts, covered = [], []
        records = ((m,) for m, group in groups.items() for _ in group)
        for lo, hi in intervals(counts, LIMIT-extra, records):
            group = [m for m in counts if lo <= m and (not hi or m < hi)]
            covered.extend(group)
            value = extra + sum(counts[m] for m in group)
            number = sum(len(groups[m]) for m in group)
            heavy = value > LIMIT or number > 24
            if heavy:
                m, = group
                assert left > 1
                child = split(onward[m], [(lo, hi)]+stack, extra+pool.bit_count())
                term = f'(ForceSplit.finish {child})'
            else:
                stats['decisions'] += 1
                stats['peak cost'] = max(stats['peak cost'], value)
                stats['peak tuples'] = max(stats['peak tuples'], number)
                stats['depth'] = max(stats['depth'], 1+len(stack))
                label = f'check83_{i}_{len(decisions)}'
                if row or stack:
                    expr = f'screenChunk {name} {row} {stack} {lo} {hi}'
                    proof = f'(.inr guard83_{i})' if row else '(r := 0) (.inl rfl)'
                    term = f'(costly_screen {proof} {label})'
                else:
                    expr = f'budgetChunk {name} 6 6 38 true {lo} {hi}'
                    term = f'(costly_chunk {label})'
                decisions.append([f'theorem {label} :', f'    ({expr}).all',
                                  f'      (costly {name} 6 38) = true := by decide +kernel', ''])
            if not stack and (row or heavy):
                term = f'(ForceSplit.first {term})'
            parts.append(term)
        assert covered == list(counts)
        joined = join_parts(parts)
        return joined.replace('Between.join', 'ForceSplit.join') if stack else joined

    proof = split(pool, [], 0)
    visit.cache_clear()
    cost = [f'private theorem cost83_{i} : Costly {name} 6 7 38 :=',
            '  Costly.of_between', '    '+proof, '']
    return decisions, cost, counts


def module(imports, body):
    lines = [f'import MathProofs.Erdos151.Ramsey{x}' for x in imports]
    lines += ['', '/-! Generated by checks/forced83.py for the 83-edge test at order 27. -/',
              f'namespace {PACKED}', '', 'set_option maxRecDepth 65536',
              'set_option maxHeartbeats 800000000', 'set_option Elab.async false', '']
    return '\n'.join(lines + body + [f'end {PACKED}', ''])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='write Lean sources to an existing directory')
    args = parser.parse_args()
    graphs = load(19, 38)
    names = list(graphs)
    text = (FAMILY/'RamseyPackNineteen.lean').read_text()
    raw = re.search(r'def family19_38 : Family :=\s*\[([^\]]+)\]', text)[1]
    assert [s.strip() for s in raw.split(',')] == names
    files, parts, stats, counts = {}, [], Counter(), Counter()

    def emit(start, end, decisions, lines):
        base = ['ForcedRanges', 'PackNineteen']
        imports = []
        for pos in range(0, len(decisions), BATCH):
            block = decisions[pos:pos+BATCH]
            stats['peak module'] = max(stats['peak module'], len(block))
            body = [line for check in block for line in check]
            if pos+BATCH < len(decisions):
                imports.append(f'Forced83Part{start}Check{pos}')
                files[imports[-1]] = module(base, body)
            else:
                lines = ['private '+s if s.startswith('theorem ') else s for s in body] + lines
        batch = f'forced83Batch{start}'
        parts.append(batch)
        family = ',\n     '.join(names[start:end])
        term = ''.join(f'(Forced.cons cost83_{i}\n    ' for i in range(start, end))
        lines.extend([f'theorem {batch} : Forced', f'    [{family}] 6 7 38 :=',
                      '  '+term+'Forced.nil'+')'*(end-start), ''])
        files[f'Forced83Part{start}'] = module(imports or base, lines)

    start, decisions, lines = 0, [], []
    for i, (name, graph) in enumerate(graphs.items()):
        checks, cost, totals = certificate(i, name, graph, stats)
        if totals:
            print(name, dict(sorted(totals.items())), flush=True)
            counts.update(totals)
            stats['surviving cores'] += 1
        if decisions and len(decisions)+len(checks) > BATCH:
            emit(start, i, decisions, lines)
            start, decisions, lines = i, [], []
        decisions.extend(checks)
        lines.extend(cost)
    emit(start, len(names), decisions, lines)
    proof = join_parts(parts).replace('Between.join', 'Forced.append')
    imports = [stem for stem in files if 'Check' not in stem]
    files['Forced83'] = module(imports, ['theorem forced83_19_38 : Forced family19_38 6 7 38 :=',
                                        '  '+proof, ''])
    assert stats['surviving cores'] == 10 and counts == {40: 22, 41: 40, 42: 12}
    assert stats['screens'] == 15 and stats['tuples'] == 16709
    assert stats['comparisons'] == 1_018_680_882
    assert stats['decisions'] == 6392 and len(files) == 154
    assert stats['peak cost'] <= LIMIT and stats['peak tuples'] <= 24
    assert stats['peak module'] <= BATCH and stats['depth'] == 6
    for stem, source in files.items():
        path = (args.write or FAMILY)/f'Ramsey{stem}.lean'
        if args.write:
            path.write_text(source)
        else:
            assert path.read_text() == source, path
    if not args.write:
        assert {p.stem for p in FAMILY.glob('RamseyForced83*.lean')} == {'Ramsey'+s for s in files}
    print(len(graphs), 'cores,', len(files), 'modules, forced counts', dict(sorted(counts.items())))
    print(dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
