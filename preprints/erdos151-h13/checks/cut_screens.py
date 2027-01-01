"""Replay both cut windows and each screened interval by induced independence numbers."""
from ast import literal_eval
from collections import defaultdict
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_replay import FAMILY, search
from cut_tables import FLOORS


def windows():
    def rows(module, name):
        src = (FAMILY/f'Ramsey{module}.lean').read_text().split('def '+name, 1)[1]
        return set(literal_eval(src.split(':=', 1)[1].split(']', 1)[0].strip()+']'))
    main = rows('FocusedRows', 'ordinaryCuts')
    shared = rows('TightRows', 'remainingCuts')
    focus = shared | {(21, 52, 16, 32)}
    root = shared | {(21, 52, 15, 27)}
    for focused in (False, True):
        seen = set()
        for n, e in [(19, 36), (20, 43), (20, 44), (21, 50), (21, 51), (21, 52)]:
            for q in range(18):
                low = 32 if q == 16 else FLOORS[5][q]
                hi = low
                if focused and e == 52:
                    hi = {14: 21, 15: 27, 16: 33}.get(q, low)
                elif q == 14 and e not in (50, 51):
                    hi = 21
                elif q == 15 and n >= 20:
                    hi = {44: 27, 51: 27, 52: 28}.get(e, 26)
                seen.update((n, e, q, b) for b in range(low, hi))
        assert seen == (main if focused else root | (main-focus)) and len(seen) == 13
    print('ordinary', len(main), 'shared', len(shared), 'rooted', len(root | (main-focus)))


def check(module, graphs):
    text = (FAMILY/f'Ramsey{module}.lean').read_text()
    separate = module in ('CutTo44From15', 'CutTo51From15', 'CutTo52From16')
    hints = {tag: literal_eval(raw) for tag, raw in re.findall(
        r'def tests(\w+) : List \(ℕ × ℕ\) := (\[.*?\])', text)}
    sizes = {tag: len(literal_eval(raw)) for tag, raw in re.findall(
        r'def codes([\d_]+) : List ℕ :=\s*(\[[^\]]*\])', text)}
    jobs = defaultdict(list)
    slices = defaultdict(list)
    records = {}
    for tag, i, g, k, d, t, goal, lo, hi in re.findall(
            r'private theorem slice(\w+)_(\d+) : Between \(completions (\w+) (\d+) (\d+) (\d+)\)'
            r'\s+\(([^)]*)\) (\d+) (\d+) :=', text):
        assert int(i) == len(slices[tag])
        assert f'validTests {g} tests{tag} = true' in text
        if tag.startswith('Floor'):
            assert goal == 'fun _ => False'
            assert f'empty_chunk (d := {int(d)-1}) sub{tag} ' in text
            sizes[tag] = 0
        else:
            assert goal.endswith(' catalogue orders'+tag)
            assert (f'tuples{tag}_{i} : chunk {g} {k} {int(d)-1} {t} {lo} {hi} tests{tag} =\n'
                    f'    (recordsBetween orders{tag} {lo} {hi}).map Prod.fst') in text
            if separate:
                assert f'record_chunk_of_valid sub{tag} tuples{tag}_{i} valid{tag}_0\n' in text
            else:
                assert f'record_chunk sub{tag} tuples{tag}_{i} ' in text
        slices[tag].append((int(lo), int(hi), tag))
        jobs[g, k, d, t].append(slices[tag][-1])
    for tag, g, k, d, t, lo, hi in re.findall(
            r'theorem part([\d_]+) : NumberedBetween (\w+) (\d+) (\d+) (\d+) \d+ \w+ (\d+) (\d+)', text):
        jobs[g, k, d, t].append((int(lo), int(hi), tag))
    for tag, g, k, d, t in re.findall(
            r'theorem (?:check|step)([\d_]+) : coversCuts (\w+) (\d+) (\d+) (\d+) ', text):
        if tag not in slices:
            jobs[g, k, d, t].append((0, 0, tag))
        raw = text.split(f'def orders{tag} ', 1)[1].split('\n\n', 1)[0]
        records[tag] = [tuple(literal_eval(xs)) for xs in re.findall(r'\((\[[\d, ]+\]),', raw)]
        sizes[tag] = len(records[tag])
        assert sizes[tag] == raw.count('([')
        if separate:
            offsets = list(range(0, max(1, sizes[tag]), 8))
            assert text.count(f'private theorem valid{tag}_') == len(offsets)
            for i in offsets:
                suffix = f'(orders{tag}.drop {i})' if i else f'orders{tag}'
                step = text.split(f'private theorem valid{tag}_{i} : ', 1)[1].split('\n\n', 1)[0]
                assert step.startswith(f'recordsValid {g} ') and f' catalogue {suffix} = true :=\n' in step
                if i == offsets[-1]:
                    assert step.endswith('  by decide +kernel') and sizes[tag]-i <= 8
                else:
                    assert step.endswith(f'  recordsValid_step orders{tag} {i} 8 (by decide +kernel) valid{tag}_{i+8}')
    assert set(hints) == set(sizes) == {tag for parts in jobs.values() for _, _, tag in parts}
    counts, kept = [], []
    for (g, k, d, t), parts in jobs.items():
        args = graphs[g], int(k), int(d), int(t)
        cand = sorted(search(*args, pairs_only=True))
        start = prev = 0
        passed = []
        for j, (lo, hi, tag) in enumerate(parts):
            assert prev == lo and (hi > lo or hi == 0) and (hi == 0) == (j == len(parts)-1)
            prev = hi
            end = start
            before = len(passed)
            while end < len(cand) and (not hi or cand[end][0] < hi):
                xs = cand[end]
                assert lo <= xs[0]
                if all(s+sum(not a & x for x in xs) <= int(k)+1 for a, s in hints[tag]):
                    passed.append(xs)
                end += 1
            kept.append(len(passed)-before)
            if tag in records:
                assert passed[before:] == [xs for xs in records[tag]
                                           if lo <= xs[0] and (not hi or xs[0] < hi)]
            if tag not in slices:
                assert kept[-1] == sizes[tag], tag
            counts.append(end-start)
            start = end
        assert start == len(cand) and prev == 0
        assert len(passed) == sum(sizes[tag] for tag in {p[2] for p in parts})
        assert passed == sorted(search(*args))
    print(module, len(jobs), len(counts), sum(counts), max(counts),
          sum(sizes.values()), max(kept), sum(map(len, hints.values())))
    if separate:
        print(module, 'numbering batches', text.count('private theorem valid'), 'limit 8')


def main():
    # A four-cycle rooted at one vertex needs the same row twice.
    assert list(search((0,), 1, 2, 2)) == [(1, 1)]
    assert not list(search((0,), 1, 2, 0))
    windows()
    names = ('TightOrders', 'CutSmall', 'CutFive', 'PackSmall', 'PackFifteen', 'PackFourteen')
    sources = '\n'.join((FAMILY/f'Ramsey{n}.lean').read_text() for n in names)
    graphs = {name: tuple(literal_eval(raw)) for name, raw in re.findall(
        r'def ((?:tight|graph|mask)[\d_]+) : List ℕ :=\s*(\[[\d, ]+\])', sources)}
    print('module searches intervals candidates peak numberings peak witnesses')
    for module in ('TightFloors', 'TightRows', 'TightImages',
                   'CutTo44From15', 'CutTo51From15', 'CutTo52From14', 'CutTo52From15', 'CutTo52From16',
                   'PackFourteen', 'PackFifteen', 'PackTwenty', 'PackNineteen'):
        check(module, graphs)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
