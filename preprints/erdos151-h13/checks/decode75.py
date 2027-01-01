"""Reconstruct positive witnesses and both inherited continuations.

This checks ordering, budget, interval joins and the encoded
permutations. For exhaustiveness run cut75.py as well.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut75 import FAMILY, WINDOW, inputs
from decode74 import decode, numbered


def run():
    text = '\n'.join(p.read_text() for p in sorted(FAMILY.glob('RamseyLocal75*.lean')))
    pattern = r'def (table\d+) : Good Next.NoSeven :=\s*⟨\[([\d, ]+)\]'
    targets = numbered(text, pattern, 26, 75, 23409)
    bases = {}
    for q, c in WINDOW:
        d = 25-q
        for i, (name, g) in enumerate(inputs(q, c).items()):
            tag = f'Q{q}E{c}X{i}'
            bases[tag] = f'Next.NoSeven 6 {d} {75-c-d} 26 {name}', g
    counts, intervals, seen, peak = decode(text, bases, targets, 1 << 21)
    assert len(bases) == 4 + 15 + 479 + 10119 + 11 + 417 + 10447 + 1
    assert counts == {26: 297378} and peak == 253
    print('bases', len(bases), 'split', len(intervals), 'intervals', sum(map(len, intervals.values())))
    print('decoded', sorted(counts.items()), 'targets', len(seen), 'peak list', peak)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    run()
