"""Generate or compare sequential numbering certificates for the cap-seven cuts.

A list is aligned with completions in Lean search order. The low ten bits
select the target. Subsequent five-bit fields select the slots in order.
Only the generator uses canonical labeling. See packed_replay.py for the
separate subset calculation and slot-by-slot check.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from cut_witnesses import chunks
from cut_families import FAMILY, NS, select
from floor_extensions import canonical_order, extensions, graphs, valid

# (module, imports, cap/order/edges/slope/count)
STAGES = [
    ('Small', ['CutFive', 'PackedCuts'],
     [(3, 6, 3, 1, 1), (4, 10, 11, 1, 2), (4, 10, 12, 2, 10), (5, 14, 21, 3, 16)]),
    ('First', ['PackSmall'], [(6, 19, 37, 5, 11)]),
    ('Fifteen', ['PackSmall'], [(5, 15, 27, 4, 101)]),
    ('Twenty', ['PackFifteen'], [(6, 20, 45, 7, 479)]),
    ('Fourteen', ['PackSmall'], [(5, 13, 15, 2, 1), (5, 14, 22, 2, 177)]),
    ('Nineteen', ['PackFourteen'], [(6, 19, 38, 5, 417)]),
    ('Lower', ['PackFourteen'], [(4, 9, 7, 1, 1), (5, 13, 16, 1, 4),
                                (6, 17, 24, 1, 0), (6, 17, 25, 3, 2),
                                (6, 18, 30, 2, 1), (6, 18, 31, 3, 15)]),
]


def prior():
    result = {}
    for k, q, c in [(2, 4, 2), (3, 7, 6), (3, 7, 7), (4, 10, 10), (4, 11, 16), (5, 15, 26)]:
        tag = f'{q}_{c}'
        gs = graphs(k, q, c)
        result[q, c] = ('group'+tag, 'known'+tag, {g: f'graph{tag}_{i}' for i, g in enumerate(gs)})
    for k, q, c in [(4, 11, 15), (5, 14, 20), (5, 15, 25)]:
        g, = graphs(k, q, c)
        result[q, c] = (f'[tight{q}]', f'known{q}', {g: f'tight{q}'})
    return result


def collect(k, n, e, q, c, g):
    d = n-1-q
    records = {}
    for src in extensions(g, k, d, e-d-c, 0):
        rows = tuple(x & ((1 << q)-1) for x in src[q:-1])
        assert rows not in records and len(rows) == d
        key, order = canonical_order(src)
        assert sorted(order) == list(range(n)) and n <= 32
        records[rows] = (key, sum(x << (5*j) for j, x in enumerate(order)))
    # walk visits masks in numeric order. The pool keeps that order even
    # though each individual output has nondecreasing (size, mask).
    return dict(sorted(records.items()))


def emit_chunks(lines, tag, name, g, k, d, t, n, family, codes):
    jobs = []
    ordered = []
    spec = f'NumberedBetween {name} {k} {d} {t} {n} {family}'
    for j, (lo, hi, rows, tests) in enumerate(chunks(g, k, d, t, codes)):
        suffix = f'{tag}_{j}'
        ordered.extend(rows)
        values = ',\n   '.join(codes[r] for r in rows)
        jobs.append(f'part{suffix}')
        lines.extend([f'def tests{suffix} : List (ℕ × ℕ) := {tests}', '',
                      f'def codes{suffix} : List ℕ :=', f'  [{values}]', '',
                      f'theorem part{suffix} : {spec} {lo} {hi} :=',
                      f'  by apply verify_chunk (d := {d-1}) tests{suffix} codes{suffix} <;> decide +kernel', ''])
    assert ordered == list(codes)
    lines.append(f'theorem verified{tag} : {spec} 0 0 :=')
    lines.extend(f'  NumberedBetween.join {job} (' for job in jobs[:-1])
    lines.extend(['  '+jobs[-1]+')'*(len(jobs)-1), ''])


def classify(lines, known, counts, k, n, e, slope, count, split):
    tag = f'{n}_{e}'
    b, cuts = select(k, n, e, slope)
    parts = {}
    targets = set()
    for q, c in cuts:
        inputs = known[q, c][2]
        data = {name: collect(k, n, e, q, c, g) for g, name in inputs.items()}
        parts[q, c] = data
        images = {g for rs in data.values() for g, _ in rs.values()}
        targets.update(images)
        total = sum(map(len, data.values()))
        counts[k] += total
        print(tag, 'via', q, c, 'inputs', len(data), 'records', total, 'images', len(images),
              flush=True)
    assert len(targets) == count < 1024 and all(valid(g, k, e) for g in targets)
    if k < 6:
        assert targets == set(graphs(k, n, e))
    ids = {g: i for i, g in enumerate(sorted(targets))}
    names = {g: f'mask{tag}_{i}' for g, i in ids.items()}
    family = 'family'+tag
    lemma = 'covered'+tag
    known[n, e] = family, lemma, names
    for g, name in names.items():
        lines.append(f'def {name} : List ℕ := {list(g)}')
    lines.extend(['', f'def {family} : Family :=', '  ['+',\n   '.join(names.values())+']', ''])
    for (q, c), data in parts.items():
        label = f'{tag}_{q}_{c}'
        base, proof, _ = known[q, c]
        d = n-1-q
        t = e-d-c
        checks = []
        inputs = known[q, c][2]
        for i, (g, name) in enumerate(inputs.items()):
            codes = {r: str(1024*order + ids[key]) for r, (key, order) in data[name].items()}
            cs = f'codes{label}_{i}'
            ck = f'verified{label}_{i}'
            checks.append(ck)
            if split:
                emit_chunks(lines, f'{label}_{i}', name, g, k-1, d, t, n, family, codes)
            else:
                lines.extend([f'def {cs} : List ℕ :=', '  ['+',\n   '.join(codes.values())+']', '',
                              f'theorem {ck} : verify {name} {k-1} {d} {t} {n} {family} {cs} = true :=',
                              '  by decide +kernel', ''])
        lines.append(f'theorem proof{label} : Verified {base} {k-1} {d} {t} {n} {family} :=')
        cons = 'consChunks' if split else 'cons'
        lines.extend(f'  Verified.{cons} {ck} (' for ck in checks)
        lines.extend(['  Verified.nil'+')'*len(checks), '',
                      f'theorem case{label} {{V : Type*}} [Fintype V] :',
                      f'    Branch V {k} {n} {e} {d} {c} {family} :=',
                      f'  branch {proof} proof{label} rfl rfl', ''])
    pairs = ','.join(f'({n-q-1},{c})' for q, c in cuts)
    lines.extend([f'theorem {lemma} {{V : Type*}} [Fintype V] : Known V {k} {n} {e} {family} := by',
                  f'  refine assemble (k := {k-1}) {slope} {b} [{pairs}] (by decide) (by decide)',
                  '    (by decide +kernel) ?_', '  intro z mem',
                  '  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem',
                  '  rcases mem with '+'|'.join('rfl' for _ in cuts)])
    lines.extend(f'  · exact case{tag}_{q}_{c}' for q, c in cuts)
    lines.append('')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='write Lean sources to an existing directory')
    args = parser.parse_args()
    known = prior()
    counts = Counter()
    for module, imports, steps in STAGES:
        lines = [*(f'import MathProofs.Erdos151.Ramsey{s}' for s in imports), '',
                 '/-! Generated by checks/packed_cuts.py. One code per completion. -/',
                 f'namespace {NS}.PackedCuts', '', 'set_option maxRecDepth 65536',
                 'set_option maxHeartbeats 800000000', '']
        split = module in ('Fourteen', 'Fifteen', 'Nineteen', 'Twenty')
        if split:
            lines.extend(['set_option Elab.async false', ''])
        if module == 'Small':
            for n, e in [(14, 20), (15, 25)]:
                lines.extend([f'theorem known{n} {{V : Type*}} [Fintype V] : Known V 5 {n} {e} [tight{n}] :=',
                              f'  fun h n m => ⟨tight{n},List.mem_singleton.mpr rfl,layout{n} h n m⟩', ''])
        for step in steps:
            classify(lines, known, counts, *step, split=split)
        text = '\n'.join(lines + [f'end {NS}.PackedCuts', ''])
        path = (args.write or FAMILY)/f'RamseyPack{module}.lean'
        if args.write:
            path.write_text(text, encoding='utf-8')
        else:
            assert path.read_bytes() == text.encode('utf-8'), path
    print('packed numberings', sum(counts.values()), 'by cap', sorted(counts.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
