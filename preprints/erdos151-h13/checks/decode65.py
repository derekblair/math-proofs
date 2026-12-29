"""Recover all stored permutations independently of the two searches."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut65 import BASES, CORES, FAMILY, source
from decode74 import decode, numbered


def run():
    text = '\n'.join(p.read_text() for p in sorted(FAMILY.glob('RamseyLocal65*.lean')))
    raw = numbered(text, r'def (raw\d+) : Graph := \[([\d, ]+)\]', 19, 39, 10447)
    targets = numbered(text, r'def (outer\d+) : Good NoSeven :=\s*⟨\[([\d, ]+)\]', 25, 65, 396)
    defs = set(text.splitlines())
    for i in range(len(raw)):
        assert f'def inner{i} : Good Joint := ⟨raw{i},proofI{i},charge{i},Last.proofQ19E39X{i},Last.Wide.proofQ19E39X{i}⟩' in defs
        assert f'theorem charge{i} : Costly raw{i} 6 7 39 :=' in defs
        targets[f'inner{i}'] = raw[f'raw{i}']
    bases = {}
    for q, c in [*BASES, *CORES]:
        for i, (name, g) in enumerate((raw if c == 39 else source(q, c)).items()):
            assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
            tag = 'I' + name[3:] if c == 39 else f'Q{q}E{c}X{i}'
            n, e, k, prop = (19, 39, 5, 'Joint') if q < 16 else (25, 65, 6, 'NoSeven')
            d = n-1-q
            spec = f'{prop} {k} {d} {e-c-d} {n} {name}'
            assert tag not in bases
            bases[tag] = spec, g
    counts, intervals, seen, peak = decode(text, bases, targets)
    assert counts == {19: 278466, 25: 7866}
    print('bases', len(bases), 'split', len(intervals), 'intervals', sum(map(len, intervals.values())))
    print('decoded', sorted(counts.items()), 'targets', len(seen), 'peak list', peak)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    run()
