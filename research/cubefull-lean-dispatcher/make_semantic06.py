#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import lcm
import re
import sys

aff=lambda a,b,c:(a,b,c,a,b,c)
a=aff(1,0,0); b=aff(0,1,0); c=aff(0,0,1)
m6=range(6); vars=[tuple(int(i==j) for i in m6) for j in m6]
def add(*xs):return tuple(sum(x[i] for x in xs) for i in m6)
def scale(k,x):return tuple(k*u for u in x)
def sub(x,y):return add(x,scale(-1,y))
def rows(plane_factor):
    h=scale(plane_factor,a)
    L=[scale(F(1,2),sub(a,h)),sub(vars[0],h),sub(vars[3],h)]
    T=[scale(F(1,2),sub(b,h)),sub(vars[1],h),sub(vars[4],h)]
    opts=[('.left '+str(i),add(c,h,scale(F(1,3),l))) for i,l in enumerate(L)]
    opts += [('.right '+str(j),add(c,h,scale(F(1,3),t))) for j,t in enumerate(T)]
    opts += [(f'.cross {i} {j}',add(c,h,scale(F(3,14),l),scale(F(4,14),t)))
             for (i,l),(j,t) in product(enumerate(L),enumerate(T))]
    out=[]
    for tag,x in opts:
        q=tuple(-u for u in x)+(F(247,1000),)
        d=lcm(*(u.denominator for u in q))
        out.append((tag,tuple(int(d*u) for u in q),d))
    return out
def fmt(r):return '⟨'+', '.join(map(str,r))+'⟩'

def main():
    source=Path(sys.argv[1]).read_text()
    found=re.findall(r'\(\[⟨([^⟩]+)⟩\], \.leaf \(\(IntBatch(\d+)\.payload\[(\d+)\]\?\)\.getD \[\]\)\)',source)
    assert len(found)==30
    suffix=''
    for name,p,chunk in [('lowB',F(9,32),found[:15]),('highB',F(9,16),found[15:])]:
        entries=[]
        for (tag,row,d),(raw,b,k) in zip(rows(p),chunk):
            assert tuple(map(int,raw.split(',')))==row,(name,tag,row,raw)
            entries.append(f'  ⟨{tag}, {fmt(row)}, {d}, ((IntBatch{b}.payload[{k}]?).getD [])⟩')
        suffix+=f'def {name} : List Entry := [\n'+',\n'.join(entries)+'\n]\n\n'
    Path(sys.argv[2]).write_text(suffix)

if __name__=='__main__':main()
