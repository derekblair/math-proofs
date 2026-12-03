#!/usr/bin/env python3
"""Independent literal and cyclic-bitset replay of a nondegenerate rank-three motif."""
from itertools import combinations,permutations
from pathlib import Path
from sys import argv
from verify_affine_line import P,W,G,tr,edge,coords,pair_phases
from shape_replay import graph

line=Path(argv[1]).read_text()
s=line.split('|')
raw=list(map(int,s[0].split()))
assert len(raw)==9 and len(s)==4
Q=tuple(tuple(raw[j:j+3])for j in (0,3,6))
assert len({x for a,b,z in Q for x in (a,b)})==6
E=graph(W,list(G),Q); rows=[]; seen=set()
for token in s[1:]:
    a,b,c,k,*C=map(int,token.split())
    assert len(C)==k and k in (4,8,16,32) and len(set(C))==k
    rows.append((a,b,c))
    for t in range(P):
        D=[tr(z,t)for z in C]
        edges=frozenset(edge(x,y)for x,y in zip(D,D[1:]+D[:1]))
        assert edges not in seen
        seen.add(edges)
        got={o:[]for o in Q}
        for e in edges:
            o=E[e]
            if o is not None:got[o].append(coords(o,e))
        assert got=={o:[(x+t)%P]for o,x in zip(Q,(a,b,c))}
d=[0]*P
for p in permutations(range(3)):
    q=sum(x>y for x,y in combinations(p,2))
    d[sum(rows[i][p[i]]for i in range(3))%P]+=(-1)**q
assert sum(d)==0 and any(d)
print('literal cycles',len(seen),'cyclotomic determinant folded coefficients',d)

F=(1<<P)-1
def shift(m,s):
    s%=P
    return ((m<<s)|(m>>(P-s)))&F
def cover(rows):
    a,b,c=rows[0]
    for x in range(1<<P):
        for y in range(1<<P):
            A=shift(x,-a);B=shift(y,-b)
            if A&B or x.bit_count()+y.bit_count()>P:continue
            z=shift(F^(A|B),c)
            if F in (x,y,z):continue
            if all(shift(x,-u)|shift(y,-v)|shift(z,-w)==F for u,v,w in rows):
                assert x.bit_count()+y.bit_count()+z.bit_count()==P
                return x,y,z
    return None
assert cover(rows) is None
for a,b in combinations(rows,2):
    x=cover((a,b))
    assert x is not None
    assert len({(v-w)%P for v,w in zip(a,b)})==3
    print('any two of the phase rows admit a nonsaturated seven-cover',a,b,x)
for pair in combinations(Q,2):
    p=pair_phases(pair)
    assert len(p)<=1
    print('exact binary phases',pair,p)
