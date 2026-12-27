"""Emit exact order-22 searches from the committed cap-five families."""
import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut_families import FAMILY, branch, header, output
from floor_extensions import valid


def smaller(q, c, count):
    text = (FAMILY/'RamseyCutFive.lean').read_text()
    group = f'group{q}_{c}'
    names = re.search(rf'def {group} : Family := \[([^\]]+)\]', text)[1].split(',')
    entries = {}
    for name in names:
        masks = re.search(rf'def {name} : List ℕ := \[([\d, ]+)\]', text)[1]
        g = tuple(map(int, masks.split(',')))
        assert len(g) == q and valid(g, 5, c)
        entries[g] = name
    assert len(entries) == len(names) == count
    return group, entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='write into an existing Lean source directory')
    args = parser.parse_args()
    text = (FAMILY/'RamseyActiveExamples.lean').read_text()
    mask = re.search(r'bitGraph 22\s+\[([\d,\s]+)\]', text)[1]
    target = tuple(map(int, mask.split(',')))
    assert len(target) == 22 and valid(target, 6, 60)
    lines = header('CutFive', generator='tight22.py')
    lines += ['set_option Elab.async false', '', f'def tight22 : List ℕ := {list(target)}', '']
    for e in (59, 60):
        family = ('[]', {}) if e == 59 else ('[tight22]', {target: 'tight22'})
        for q, c, count in [(15, 26, 7), (16, 32, 5)]:
            total, images = branch(lines, smaller(q, c, count), 6, 22, e, q, c, family,
                                   f'known{q}_{c}')
            assert total == (0 if e == 59 else 2 if q == 15 else 4)
            assert images == set(family[1])
    output(args, lines, 'Exact22')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
