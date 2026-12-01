#!/usr/bin/env python3
from itertools import product

def good(d,m):
    return all(not (d+m<=t<=d+2*m) for t in (8,16,32))

names="PHBO"
types={names[d-5]+str(m):(d,m) for d in range(5,9) for m in range(d+1) if good(d,m)}
assert list(types) == "P0 P1 P4 P5 H0 H3 H4 B0 B2 B3 B4 O1 O2 O3".split()
def pair(X,Y):
    d,m=types[X]; e,n=types[Y]
    return tuple(t for t in range(3) if t<=min(m,n)
                 and 2-t<=min(d-m,e-n) and good(d+e-2,m+n-t))
def row(X):
    return {Y:pair(X,Y) for Y in types if pair(X,Y)}
def decode(s):
    return {x.split(':')[0]:tuple(map(int,x.split(':')[1])) for x in s.split()}
expected={
'O1':'P0:0 P1:01 H0:0 H4:0 B0:0 B3:0 B4:01 O2:0 O3:01',
'O2':'P0:0 P1:1 H3:0 H4:01 B2:0 B3:01 B4:012 O1:0 O2:01 O3:012',
'O3':'P4:1 P5:2 H3:01 H4:012 B2:01 B3:012 B4:012 O1:01 O2:012 O3:012',
'P4':'B4:1 O3:1',
'P5':'B4:2 O3:2',
'H3':'P0:0 P1:1 H4:0 B3:0 B4:01 O2:0 O3:01',
'B2':'P0:0 P1:1 H0:0 H4:0 B3:0 B4:01 O2:0 O3:01',
}
for X,s in expected.items():
    assert row(X)==decode(s),(X,row(X),s)
lo=['P0','P1','H0']
for X,Y in product(lo,['H4','B3','B4']): assert not pair(X,Y)
assert not pair('P1','B4') and not pair('P0','P0')
assert {Y for Y,t in row('P1').items() if 0 in t and Y[0] != 'O'}==set(lo+['B0'])
for m in (1,2): assert not good(14,m)
assert not good(8+5+5+6-8,0)
for X in ['O1','O2','O3']: print(X,*[f"{Y}:{''.join(map(str,t))}" for Y,t in row(X).items()])
print("Exact face and pair palettes, low/high separation and O1 witness arithmetic passed")
assert set(row('O1')) & {'O1','O2'} == {'O2'}
assert pair('O1','O2') == (0,)
assert not pair('O2','O1') == (1,)
assert pair('O2','P0')==(0,) and pair('O2','P1')==(1,)
assert not pair('O2','H0')
assert not (set(lo)&set(row('O3')))
assert all(2 not in pair('O2', Y) for Y in lo+['O1','O2'])
assert not good(5+8+5-4,2)
print("Exact extra transition-contact and O2 witness checks passed")
assert not any(2 in ts for ts in row('H3').values())
assert not any(2 in ts for ts in row('B2').values())
assert {x for x,ts in row('H3').items() if 1 in ts}=={'P1','B4','O3'}
assert {x for x,ts in row('B2').items() if 1 in ts}=={'P1','B4','O3'}
assert {x for x,ts in row('P1').items() if 0 in ts} & {x for x,ts in row('B2').items() if 0 in ts}=={'P0','H0'}
assert not any(pair('P1',s) for s in ('B4','O3'))
for k in range(4):
    for m in range(9-k,12-k): assert not good(17+k,m)
    for m in range(9-k,11-k): assert not good(20+k,m)
print("Exact unrestricted H3 disk and B2 high-corner witness arithmetic passed")
low={'P0','P1','H0','B0'}
high={'H4','B3','B4'}
residual=low|high|{'O1','O2','O3'}
for X,Y in product(low,high): assert not pair(X,Y)
assert set(row('O3'))&low==set()
assert set(row('O2'))&low=={'P0','P1'}
assert {X for X in low|{'O1','O2'} if 1 in pair('O1',X)}=={'P1'}
assert (set(row('O1'))&low)-{'B0'}=={'P0','P1','H0'}
print("Exact cross-class and allowed octagon–heptagon contacts passed")
