#!/usr/bin/env python3
"""Transitive local import closure of Erdos151 roots in a checkout.

Prints the modules of the closure in dependency order (every module after
all of its imports), one per line, after two header lines. Only imports
under MathProofs.Erdos151 are followed; the second header line lists the
external imports. Read-only.

  python3 -IB closure101.py --checkout "$checkout/lean" --list modules.txt \\
      RamseyGuard100 RamseyMap100
"""
import argparse
import re
import sys
from pathlib import Path

MOD = 'MathProofs.Erdos151.'
IMP = re.compile(r'^import\s+(\S+)', re.M)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--checkout', type=Path, required=True, help='the lean directory of the checkout')
    ap.add_argument('--list', type=Path, help='write the dependency-ordered stems here')
    ap.add_argument('roots', nargs='+')
    a = ap.parse_args()
    root = a.checkout.resolve()
    mods = {}
    for p in (root / 'MathProofs' / 'Erdos151').glob('*.lean'):
        mods[p.stem] = p
    texts = {k: v.read_text() for k, v in mods.items()}
    ext, seen, order = set(), set(), []

    def visit(n):
        if n not in texts:
            sys.exit(f'unknown module {n}')
        if n in seen:
            return
        seen.add(n)
        for m in IMP.findall(texts[n]):
            if m.startswith(MOD):
                visit(m.removeprefix(MOD))
            else:
                ext.add(m)
        order.append(n)

    for r in a.roots:
        r = r.removeprefix(MOD)
        if r not in mods:
            sys.exit(f'unknown module {r}')
        visit(r)
    print('closure', len(order))
    print('external', sorted(ext))
    for n in order:
        print(MOD + n)
    if a.list:
        a.list.write_text(''.join(MOD + n + '\n' for n in order))


if __name__ == '__main__':
    main()
