"""Extract table and interval literals from stream100.py for decode100.cpp.

Use the recorded forward counts only for the last comparison in each
branch. The decoder reconstructs rows without the original slot search.
"""
import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from peel98 import graph
from seeds94 import tables
from stream100 import LAYOUTS, MIDDLE, OUTER, digest, generate, inputs

MID = re.compile(r'\[([0-9, ]+)\]')
CUT = re.compile(r'def cut(\d+) : Good Settled :=\n  ⟨(\[[\d,]+\]|Positive97\.graph\d),')
INTERVAL = re.compile(
    r'theorem q(\d+)e(\d+)x(\d+)p(\d+) : Interval (.+) (\d+) (\d+) := by\n'
    r'  apply Map100.part \(d := (\d+)\) \[([^\]]*)\] \[([^\]]*)\]\n  decide \+kernel')


# In order of increasing (order, edges) of the input table.
TIED = {
    19: [23460, 0, 77848, 352549, 106685, 408, 18280, 26385, 354],
    25: [1224, 188, 0, 86471, 514342, 192977, 1021, 31502, 1533, 14],
}


def entries(data, prior, ties):
    assert digest(prior/'67.counts') == 'c09e8ec91ba5d81c5d5b179129b1bccc619f2b5bf6aec2210471e7f0e3d5540d'
    assert digest(data/'14.g') == '5bf0b660e935b0fa03d86d471a10d936eb0a283411a31fb47b24a187b0101642'
    counts = {}
    for line in (prior/'67.counts').read_text().splitlines():
        if 'total' not in line:
            n, q, c, num, _, kept, _ = map(int, line.split())
            counts[n, q, c] = num, kept
    for n, keys in [(19, MIDDLE), (25, OUTER)]:
        for j, (q, c) in enumerate(sorted(keys)):
            count, expected = counts[n, q, c]
            print(q, c, count, TIED[n][j] if ties else expected)
            _, _, refs = inputs(q, c)
            if (q, c) in ((14, 23), (19, 40)):
                path = data/'14.g' if q == 14 else prior/'1940.cores'
                with path.open() as f:
                    for i, ref in enumerate(refs):
                        yield n, q, c, i, ref, next(f).strip()
                    assert not f.read()
            else:
                for i, (ref, g) in enumerate(zip(refs, tables(q, c), strict=True)):
                    yield n, q, c, i, ref, ' '.join(map(str, g))
            assert len(refs) == count


def check(data, prior, ties=False):
    cores = entries(data, prior, ties)
    pattern = INTERVAL
    if ties:
        pattern = re.compile(INTERVAL.pattern.replace('Interval ', r'Tie105\.Interval ')
                             .replace('Map100.part', r'Tie105\.part'))
    mid = outer = part = 0
    current = None

    def accept(name, code):
        nonlocal mid, outer, part, current
        if re.fullmatch(r'RamseyMid100P\d+', name):
            for raw in MID.findall(code):
                assert len(raw.split(',')) == 19
                print(raw.replace(',', ' '))
                mid += 1
        if re.fullmatch(r'RamseyOut100P\d+', name):
            for tag, body in CUT.findall(code):
                assert outer == int(tag)
                if outer in LAYOUTS:
                    assert body == f'Positive97.graph{LAYOUTS[outer]}'
                    print(*graph(LAYOUTS[outer]))
                else:
                    assert len(body.split(',')) == 25
                    print(body[1:-1].replace(',', ' '))
                outer += 1
        for a, b, j, p, desc, lo, hi, d, opts, digits in pattern.findall(code):
            if current is None:
                current = next(cores)
                print(current[-1])
                part = 0
            n, q, c, i, ref, _ = current
            assert (q, c, i, part) == tuple(map(int, (a, b, j, p)))
            part += 1
            assert int(d) == n-2-q
            head, prefix = ('Mid 5 19 5 40', 'numbered ') if n == 19 else ('Settled 6 25 6 67', 'cut')
            if ties:
                head = ('Window94.middle ' if n == 19 else 'Window94.outer ') + head
            assert desc == f'{head} {n-q-1} {c} {ref}'
            targets = opts.split(',') if opts else []
            codes = digits.split(',') if digits else []
            assert all(x.startswith(prefix) for x in targets)
            assert all(x.startswith('0x') for x in codes)
            print(lo, hi, len(targets), *(int(x[len(prefix):]) for x in targets))
            print(len(codes), *(x[2:] for x in codes))
            if hi == '0':
                current = None

    generate(accept, data, prior, ties=ties)
    assert current is None and next(cores, None) is None
    assert (mid, outer) == (172534, 613285)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('prior', type=Path)
    parser.add_argument('--ties', action='store_true')
    args = parser.parse_args()
    check(args.data, args.prior, args.ties)
