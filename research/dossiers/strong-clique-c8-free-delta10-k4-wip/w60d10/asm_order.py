#!/usr/bin/env python3
"""Topological order of the K4D10F/V/W/X/Y modules imported (transitively) by K4D10Y.Thm, for rebuild_all.sh.
Writes lean/assembly_modules.txt ("module flag", flag 1 = cK.sh with KGN/KGL). native, Neon review pending."""
import re, os, sys
L = '/workspace/research/STRC6/k4d10/lean'; SRC = L + '/src'
PRE = ('K4D10F', 'K4D10V', 'K4D10W', 'K4D10X', 'K4D10Y')
imp = re.compile(r'^\s*(?:public\s+)?import\s+(\S+)', re.M)
seen, order = set(), []
sys.setrecursionlimit(100000)
def visit(m):
    if m in seen: return
    seen.add(m)
    f = SRC + '/' + m.replace('.', '/') + '.lean'
    for d in imp.findall(open(f).read()):
        if d.split('.')[0] in PRE: visit(d)
    order.append(m)
visit('K4D10Y.Thm')
open(L + '/assembly_modules.txt', 'w').write(''.join(f'{m} 1\n' for m in order))
print(len(order))
