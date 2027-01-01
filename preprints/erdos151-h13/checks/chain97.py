"""Generate two standalone Lean replay chains for the weighted budget bounds.

Run from checks/ with python3 -IB chain97.py --write DIR, where DIR is a
scratch MathProofs/Erdos151 directory. Compile each family's Part files in
lexical order, then its root. Use --check DIR for byte comparison. Without
arguments the generator checks the sources and the new joins in memory.
This script neither invokes Lean nor uses results from an old block module.
"""
import argparse
from ast import literal_eval
from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import weights97 as weights
from cut_witnesses import join_parts

NS = weights.NS + '.PackedCuts.WeightCases97'
PACK = {19: 'Nineteen', 20: 'Twenty'}
INTERVAL_GROUP = 3


def weighted(case):
    """Keep all declarations of the individual replay, including both uses at six."""
    d, i, name, scale, floor, prices = case
    out = StringIO()
    with redirect_stdout(out):
        weights.replay(case)
    text = out.getvalue()
    body = text[text.index('def '):text.index('end ')]
    decl, value = body.split('\n\n', 1)[0].split(':=', 1)
    assert decl == f'def p{d}_{i} : Prices '
    assert literal_eval(value.strip()) == [(a, a.bit_count(), w) for a, w in prices]
    assert f'theorem valid_p{d}_{i} : validPrices {name} p{d}_{i} = true := by decide +kernel' in body
    assert f'theorem low_p{d}_{i} : lower {name} p{d}_{i} {scale} {floor} = true := by decide +kernel' in body
    degrees = [6, 7] if d == 6 else [d]
    assert body.count('Weight97.empty ') == len(degrees)
    for k in degrees:
        proof = (f'theorem empty_{k}_{i} : survivors {name} 6 {k} {weights.JOBS[k][2]} false = [] :=\n'
                 f'  Weight97.empty valid_p{d}_{i} low_p{d}_{i} (by decide +kernel)')
        assert body.count(proof) == 1
    return body


def exceptions():
    """Extract all and only the 13 remaining interval proofs, including Part000."""
    stem = 'RamseyBlock19E38'
    root = (weights.FAMILY / (stem + '.lean')).read_text()
    labels = {f'empty25_19_38_{i}': i for i in weights.LEFT}
    pieces = defaultdict(list)
    pattern = re.compile(r'^theorem (empty25_19_38_\d+)_(\d+) : budgetChunk '
                         r'(mask19_38_\d+) 6 4 21 false (\d+) (\d+) = \[\] := by decide \+kernel$', re.M)
    for file in sorted(weights.FAMILY.glob(stem + 'Part*.lean')):
        for match in pattern.finditer(file.read_text()):
            label, j, mask, lo, hi = match.groups()
            if label not in labels:
                continue
            seq = pieces[label]
            assert mask == f'mask19_38_{labels[label]}' and int(j) == len(seq)
            assert int(lo) == (seq[-1][1] if seq else 0) and (not seq or int(lo) > 0)
            assert int(hi) == 0 or int(hi) > int(lo)
            seq.append((match.group(), int(hi)))
    assert set(pieces) == set(labels) and sum(map(len, pieces.values())) == 527
    for label, i in sorted(labels.items(), key=lambda p: p[1]):
        seq = pieces[label]
        assert seq[-1][1] == 0
        # Comparing the complete binary term also checks order and parenthesization.
        leaves = [f'(empty_budget_chunk {label}_{j})' for j in range(len(seq))]
        head = f'theorem {label} : survivors mask19_38_{i} 6 5 21 false = [] :=\n'
        join = head + '  Between.empty\n    ' + join_parts(leaves) + '\n\n'
        assert root.count(join) == 1
        for start in range(0, len(seq), INTERVAL_GROUP):
            body = ''.join(s + '\n\n' for s, _ in seq[start:start+INTERVAL_GROUP])
            if start + INTERVAL_GROUP >= len(seq):
                body += join
            yield body


def assemble(q, c, degrees, masks):
    """Reproduce the original 32-table chunks and final Blocked statements."""
    old = (weights.FAMILY / f'RamseyBlock{q}E{c}.lean').read_text()
    pack = (weights.FAMILY / f'RamseyPack{PACK[q]}.lean').read_text()
    literal = pack.split(f'def family{q}_{c} : Family :=', 1)[1].split(']', 1)[0]
    assert re.findall(r'mask\d+_\d+_\d+', literal) == masks
    for d in degrees:
        _, _, t = weights.JOBS[d]
        label = f'{q+d+1}_{q}_{c}'
        chunks = []
        for start in range(0, len(masks), 32):
            part = f'part{label}_{start}'
            chunks.append(part)
            group = masks[start:start+32]
            head = f'theorem {part} : Blocked\n    [' + ',\n     '.join(group) + f'] 6 {d} {t} :=\n'
            assert old.count(head) == 1
            yield head
            for i in range(start, start+len(group)):
                name = f'empty{label}_{i}' if d == 5 and i in weights.LEFT else f'empty_{d}_{i}'
                yield f'  Blocked.cons {name} (\n'
            yield '  Blocked.nil' + ')'*len(group) + '\n\n'
        proof = chunks[-1]
        for chunk in reversed(chunks[:-1]):
            proof = f'Blocked.append {chunk} (\n    {proof})'
        final = f'theorem block{label} : Blocked family{q}_{c} 6 {d} {t} :=\n  {proof}\n\n'
        assert old.count(final) == 1
        yield final


def family(q, c, degrees, bodies):
    """Serialize large decisions. Only the first part imports external modules."""
    masks = list(weights.load(q, c))
    stem = f'RamseyWeight97Q{q}E{c}'
    imports = [f'RamseyPack{PACK[q]}', 'RamseyWeighted97']
    files = {}
    root = ''.join(assemble(q, c, degrees, masks))
    for j, body in enumerate(bodies + [root]):
        name = stem if j == len(bodies) else stem + f'Part{j:03}'
        files[name] = (''.join(f'import MathProofs.Erdos151.{mod}\n' for mod in imports)
                       + '\n/-! Generated by checks/chain97.py. -/\n'
                       + f'namespace {NS}\nopen Weight97\n\n'
                       + 'set_option maxRecDepth 65536\nset_option maxHeartbeats 800000000\n'
                       + 'set_option Elab.async false\n\n' + body + f'end {NS}\n')
        imports = [name]
    text = ''.join(files.values())
    assert not re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b|import .*RamseyBlock', text)
    completed = re.findall(r'^theorem (\w+) : survivors (mask\w+) 6 (\d+) (\d+) false = \[\]', text, re.M)
    names = {(int(d), mask, int(t)): name for name, mask, d, t in completed}
    expected = [(d, mask, weights.JOBS[d][2]) for d in degrees for mask in masks]
    assert len(completed) == len(names) == len(expected)
    assert re.findall(r'Blocked.cons (\w+) ', root) == [names[key] for key in expected]
    intervals = text.count(' : budgetChunk ')
    assert intervals == (527 if q == 19 else 0)
    print(stem, 'parts', len(bodies), 'prices', text.count(' : Prices :='),
          'intervals', intervals, 'claims', len(completed), 'roots', len(degrees))
    return files


def generate():
    bodies = {19: [], 20: []}
    for case in weights.cases():
        q = weights.JOBS[case[0]][0]
        bodies[q].append(weighted(case))
    assert len(bodies[19]) == 404 and len(bodies[20]) == 958
    bodies[19].extend(exceptions())
    return (family(19, 38, [5], bodies[19]) |
            family(20, 45, [4, 6, 7], bodies[20]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument('--write', type=Path, help='write to an empty scratch directory')
    outputs.add_argument('--check', type=Path, help='compare with a previous generation')
    args = parser.parse_args()
    folder = args.write or args.check
    if args.check and not folder.is_dir():
        parser.error('--check requires an existing directory')
    if args.write and folder.exists() and (not folder.is_dir() or any(folder.iterdir())):
        parser.error('--write requires a new or empty directory')
    files = generate()
    if args.write:
        folder.mkdir(parents=True, exist_ok=True)
        assert not any(folder.iterdir()), folder
        for name, source in files.items():
            (folder / (name + '.lean')).write_bytes(source.encode('utf-8'))
    if folder:
        assert set(files) == {p.stem for p in folder.glob('RamseyWeight97Q*.lean')}
        for name, source in files.items():
            path = folder / (name + '.lean')
            assert path.read_bytes() == source.encode('utf-8'), path
    print('modules', len(files), 'source checks only')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
