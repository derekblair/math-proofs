#!/usr/bin/env python3
"""Exact necessary max-9 facial and pair palettes."""
from itertools import product
def hit(d,m):
    return any(d+m<=t<=d+2*m for t in (8,16,32))
types={x+str(m):(d,m) for x,d in zip('PHBON',range(5,10)) for m in range(d+1) if not hit(d,m)}
def row(x):
    d,i=types[x]
    out={}
    for y,(e,j) in types.items():
        t=tuple(k for k in range(3) if k<=min(i,j) and 2-k<=min(d-i,e-j)
                and not hit(d+e-2,i+j-k))
        if t:out[y]=t
    return out
assert [x for x in types if x[0]=='N']==['N0','N1','N2','N3','N8','N9']
assert row('N9')=={}
D={x for x,r in row('N8').items() if 2 in r}
assert D=={'H3','B2','O2'}
assert {(a,b) for a,b in product(D,repeat=2) if any(t>0 for t in row(a).get(b,()))}=={('O2','O2')}
assert hit(9+3*8-10,8+3*2-3*2-2) and hit(3*8-4,6)
assert 7+6+6+3>3*8-3
# For each H3 edge, list every neighbor able to carry a mark at its endpoint.
assert {x for x,t in row('H3').items() if 2 in t}-{'N8'}=={'N3'}
assert {x for x,t in row('H3').items() if 1 in t}=={'P1','B4','O3','N2','N3'}
small={'P0','P1','H0','H4'} # after P4/P5/H3 elimination
assert [set(row(x))&small for x in ('N0','N1','N2','N3')]==[small,small,{'H4'},{'H4'}]
assert row('N1')['P1']==(1,)
assert hit(9+5+6-6,1) and hit(9+5+5-4,1) and hit(9+5+6-4,0)
assert all(not any(y in row(x) for y in ['H4','B3','B4']) for x in ['P0','P1','H0','B0'])
print('States:',*types)
for x in types:
    print(x,*[f"{y}:{''.join(map(str,t))}" for y,t in row(x).items()])
print('Exact N8 treatment and isolated-N palette arithmetic passed')
assert row('P4')=={'B4':(1,),'O3':(1,), 'N2':(1,), 'N3':(1,2)}
assert row('P5')=={x:(2,) for x in ['B4','O3','N2','N3']}
assert {x for x,t in row('B2').items() if 2 in t}-{'N8'}=={'N3'}
high={'B4','O3','N2','N3'}
for x in high:
 assert x not in row('P1') and x not in row('P0') and x not in row('H0')
assert {x for x,t in row('B2').items() if 0 in t and 0 in row('P1').get(x,())}=={'P0','H0'}
for X in ('H3','B2'):
 assert {x for x,t in row(X).items() if 1 in t}==high|{'P1'}
assert {x for x in row('N3') if x[0] in 'PH'}-{'P4','P5'}=={'H3','H4'}
print('Exact dependent palettes and surviving small neighbor categories checked')
assert not hit(15,0) and hit(15,1) and hit(14,1)
assert hit(9+5+5-4,1)
for m in (1,2): assert hit(30,m)
for m in range(4,8): assert hit(25,m)
