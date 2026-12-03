#!/usr/bin/env python3
"""Topological list of the not-yet-built (no olean in k4d9_olean) project modules imported transitively by the given
roots (sources under lean_probe/src; Mathlib/Lean/Std/Batteries excluded). Usage: need_order.py Root1 Root2 ... (native)."""
import re, os, sys
SRC = '/workspace/research/STRC6/k4d9/lean_probe/src'; O = '/workspace/research/STRC6/k4d9_olean'
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)
seen, order = set(), []
sys.setrecursionlimit(100000)
def visit(m):
    if m in seen: return
    seen.add(m)
    f = SRC + '/' + m.replace('.', '/') + '.lean'
    if not os.path.exists(f): return
    for d in imp.findall(open(f).read()): visit(d)
    order.append(m)
for r in sys.argv[1:]: visit(r)
for m in order:
    if not os.path.exists(O + '/' + m.replace('.', '/') + '.olean'): print(m)
