#!/usr/bin/env python3
"""Deterministically computes literal orbit representatives and witness arrays."""
from itertools import product
from pathlib import Path

def at(k,m,a):
    if k==0:return m*a%9
    a,b=divmod(a,3)
    n3,v=divmod(m,3);n2,u=divmod(n3,3);x,y=divmod(n2,3)
    return ((x*a+y*b)%3)*3+(u*a+v*b)%3

def run(k):
    n=[9,81][k]
    act=[tuple(at(k,h,a) for a in range(9)) for h in range(n)]
    valid=[h for h in range(n) if len(set(act[h]))==9]
    neg=[8,56][k] # diag(2,2) encodes 2*27+2
    aw=[(0,0)]*n
    reps=[]
    pairs={}
    witnesses={}
    for h in valid:
        if h==neg:continue
        g,c=min((g,c) for g in valid if g!=neg for c in valid
                if all(act[c][act[h][a]]==act[g][act[c][a]] for a in range(9)))
        aw[h]=(g,c)
        if h==g:reps.append(g)
    for g in reps:
        central=[c for c in valid if all(act[c][act[g][a]]==act[g][act[c][a]] for a in range(9))]
        pw=[]
        cp=[]
        for a,b in product(range(9),repeat=2):
            if a==b:
                pw.append((0,0,0));continue
            d,e,c=min((act[c][a],act[c][b],c) for c in central)
            pw.append((d,e,c))
            if (a,b)==(d,e):cp.append((a,b))
        pairs[g]=cp; witnesses[g]=pw
    assert len(valid)==[6,48][k]
    assert sum(map(len,pairs.values()))==[70,80][k]
    return aw,reps,pairs,witnesses

def fmt(a):
    if isinstance(a,tuple):return '('+', '.join(map(str,a))+')'
    if isinstance(a,list):return '['+', '.join(map(fmt,a))+']'
    return str(a)

lines=['import Init','namespace ImageNine']
for name,k in [('cyc',0),('elm',1)]:
    aw,reps,pairs,w=run(k)
    lines.append(f'def {name}Acts : List (Nat × Nat) := {fmt(aw)}')
    lines.append(f'def {name}Rows : List (Nat × List (Nat × Nat)) := ['+',\n'.join(f'({g}, {fmt(p)})' for g,p in pairs.items())+']')
    for j,g in enumerate(reps):
        lines.append(f'def {name}Pair{j} : List (Nat × Nat × Nat) := {fmt(w[g])}')
    print(name,[(g,len(pairs[g]))for g in reps])
lines.append('end ImageNine')
Path('Data.lean').write_text('\n'.join(lines)+'\n')
