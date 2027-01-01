"""Emit the 26/77 checker with rows ordered by missing entries, longest first.

The forward recursion sorts by size and spends the sum of the sizes.
Instead sort by k minus the size and spend the sum of those deficits.
The subset tests, the reconstruction and the outer search are unchanged.
"""
from pathlib import Path
import sys


def reverse(folder):
    here = Path(__file__).resolve().parent
    body = (here / 'replay74.cpp').read_text().split('#ifndef RESTORE_ONLY', 1)[0]
    for old, new in [
        ('if (grow) t = k*d;', 'assert(!grow);'),
        ('group[0].push_back(0);', 'group[k].push_back(0);'),
        ('group[a].push_back(s);', 'group[k-a].push_back(s);'),
        ('visit(pool, 0, t, 0);', 'visit(pool, 0, k*d - t, 0);'),
        ('smallest of the remaining row sizes', 'smallest of the remaining deficits'),
        ('t - size(rows[i])', 't - (k - size(rows[i]))'),
    ]:
        assert body.count(old) == 1, old
        body = body.replace(old, new)
    outer = (here / 'quiet111.cpp').read_text()
    assert outer.count('#include "replay74.cpp"') == 1
    with (folder / 'reverse112.cpp').open('x') as target:
        target.write(outer.replace('#include "replay74.cpp"', body))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB reverse112.py /absolute/private/scratch')
    dest = Path(sys.argv[1])
    if not dest.is_absolute() or dest.resolve().is_relative_to(Path(__file__).resolve().parents[3]):
        raise SystemExit('use a private directory outside the checkout')
    reverse(dest)
