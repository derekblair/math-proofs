"""Decode the stored permutations at orders 18 and 25.

Run cut66.py separately for exhaustiveness and signatures66.cpp for
an independent check on eight maximal rows.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut66 import BASES, CORES, FAMILY, SPECIAL, source
from decode74 import decode, numbered


def run():
    text = '\n'.join(p.read_text() for p in sorted(FAMILY.glob('RamseyLocal66*.lean')))
    raw = numbered(text, r'def (base\d+) : Graph := \[([\d, ]+)\]', 18, 32, 382)
    pattern = r'def (table\d+) : Good Test66 :=\s*⟨\[([\d, ]+)\]'
    targets = numbered(text, pattern, 25, 66, 21493)
    lines = set(text.splitlines())
    assert f'  ⟨{list(SPECIAL)}, .inr ⟨.inr (.inr rfl), Recheck95.of_all (by decide +kernel)⟩⟩' in lines
    assert text.count('screened66 ') == 76
    assert text.count('.inr (.inl (by decide +kernel))') == 64
    for i in range(len(raw)):
        assert f'def inner{i} : Good To25 := ⟨base{i},proofI{i}⟩' in lines
        targets[f'inner{i}'] = raw[f'base{i}']
    bases = {}
    for q, c in BASES + CORES:
        n, e, k, pred = (18, 32, 5, 'To25') if q < 16 else (25, 66, 6, 'Test66')
        d = n-1-q
        for i, (name, g) in enumerate((raw if c == 32 else source(q, c)).items()):
            assert len(g) == q and sum(v.bit_count() for v in g) == 2*c
            tag = f'I{i}' if c == 32 else f'Q{q}E{c}X{i}'
            assert tag not in bases
            bases[tag] = f'{pred} {k} {d} {e-c-d} {n} {name}', g
    counts, intervals, seen, peak = decode(text, bases, targets, 1 << 21)
    assert len(bases) == 22+15+11+417+10447+1+15+382
    assert counts == {18: 19093, 25: 308955}
    print('bases', len(bases), 'split', len(intervals), 'intervals', sum(map(len, intervals.values())))
    print('decoded', sorted(counts.items()), 'targets', len(seen), 'peak list', peak)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    run()
