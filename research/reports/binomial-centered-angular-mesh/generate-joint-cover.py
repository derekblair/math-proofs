#!/usr/bin/env python3
"""Generate a binary box-cover certificate and independently replay rational arithmetic."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent
m=run_path(str(here/'replay-angular-joint-adaptive.py'))
envelope=m['envelope']
def tree(b,d=0):
    rl,rh,sl,sh=b
    if rl>sh:
        return ('leaf',0,1,d,None)
    v=envelope(*b)
    if v<2:
        return ('leaf',1,0,d,v)
    assert d<24
    if rh-rl>=sh-sl:
        cut=(rl+rh)/2
        tag='splitR'
        l,u=tree((rl,cut,sl,sh),d+1),tree((cut,rh,sl,sh),d+1)
    else:
        cut=(sl+sh)/2
        tag='splitS'
        l,u=tree((rl,rh,sl,cut),d+1),tree((rl,rh,cut,sh),d+1)
    vs=[t[4] for t in (l,u) if t[4] is not None]
    return (tag,l[1]+u[1],l[2]+u[2],max(l[3],u[3]),max(vs) if vs else None,l,u)

rows=[]
def raw(t):
    return '.leaf' if t[0]=='leaf' else '.%s (%s) (%s)' % (t[0],raw(t[5]),raw(t[6]))
def cut(t,box='root'):
    tag=t[0]
    if t[1]+t[2]<=12:
        i=len(rows)
        rows.append((f'chunk{i}',box,raw(t),t[1]))
        return f'chunk{i}'
    a,b=('rleft','rright') if tag=='splitR' else ('sleft','sright')
    return f'.{tag} ({cut(t[5],f"{box}.{a}")}) ({cut(t[6],f"{box}.{b}")})'

t=tree((Q(0),Q(3),Q(0),Q(3)))
assert t[1]==1129
assert m['ceil'](t[4]*10**8)==199999843
top=cut(t)
print('Accepted',t[1],'discarded',t[2],'maximum depth',t[3],'chunks',len(rows))
print('Certified rational upper ceiling',m['ceil'](t[4]*10**8),'/100000000')

head='namespace AgrawalIV1.JointCover\n'
tail='end AgrawalIV1.JointCover\n'
data=[head,'-- Regenerate with generate-joint-cover.py. The tree records only split directions.\n']
for name,box,expr,n in rows:
    data.append(f'def {name} : Tree := {expr}\n')
data.append(f'def compactTree : Tree := {top}\n')
(here/'JointCoverData.lean').write_text(''.join(data)+tail)

import sys
count=len(rows) if len(sys.argv)==1 else int(sys.argv[1])
proof=[head,'set_option maxHeartbeats 0\nset_option maxRecDepth 12000\n']
for name,box,expr,n in rows[:count]:
    proof.append(f'theorem check_{name} : check leafCheck {box} {name} = true := by decide +kernel\n')
if count==len(rows):
    proof.append('theorem compact_check : check leafCheck root compactTree = true := by\n')
    proof.append('  simp only [compactTree,check,'+','.join('check_'+x[0] for x in rows)+',Bool.and_self]\n')
    proof.append('#print axioms compact_check\n')
(here/'JointCoverChecks.lean').write_text(''.join(proof)+tail)
