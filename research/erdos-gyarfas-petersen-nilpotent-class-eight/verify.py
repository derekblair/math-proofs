"""Reconstruct a 64+64+2*64 barbell in an integral free class-three marker."""
from itertools import combinations
from math import gcd
from pathlib import Path
import json

# The binary digits after the leading 1 encode the X/Y word of a coefficient.
# Discard all monomials of degree over three.
I=(0,1)+(0,)*14
edges={}
for path,j in [((0,2,1),0),((0,3,4,1),1),((0,5,6,1),2)]:
    for i,(u,v) in enumerate(zip(path,path[1:])):
        edges[u,v]=j if i==0 else 0
        edges[v,u]=-edges[u,v]

def times(a,b):
    out=[0]*16
    for k in range(1,16):
        n=k.bit_length()-1
        for m in range(n+1):
            out[k]+=a[k>>m]*b[(1<<m)+(k&((1<<m)-1))]
    return tuple(out)

def letter(code):
    if not code:
        return I
    monomial=abs(code)-1
    a=list(I)
    i=1
    for d in range(1,(1 if code>0 else 3)+1):
        i=2*i+monomial
        a[i]=1 if (code>0 or d%2==0) else -1
    return tuple(a)

def lift(word,root):
    a,g=root
    assert a==word[0]
    W=[root]
    for b in word[1:]:
        g=times(g,letter(edges[a,b]))
        W.append((b,g))
        a=b
    return W

p=json.loads(Path(__file__).with_name('chart.json').read_text())
C=lift(p['w'],(0,I))
g=I
for j in p['h']:
    g=times(g,letter(j))
D=lift(p['w'],(0,g))
P=lift(p['bridge'],C[p['start']])
assert len(C)==len(D)==len(P)==65
assert C[0]==C[-1] and D[0]==D[-1]
assert P[0] in C[:-1] and P[-1] in D[:-1]
V=C[:-1]+D[:-1]+P[1:-1]
assert len(V)==len(set(V))==191
A,B,H=set(),set(),set()
for (v,a),(w,b) in combinations(V,2):
    if v!=w:
        continue
    d=[x-y for x,y in zip(a,b)]
    if any(d[2:4]):
        A.add(gcd(*d[2:4]))
    elif any(d[4:8]):
        B.add(abs(d[5]))
    else:
        pair=(d[9],d[11])
        H.add(pair if pair>(0,0) else tuple(-x for x in pair))
assert A=={1,2,3,4} and B=={1,2,3} and H=={(0,1)}
print('191 occupied sites; linear gcds',sorted(A),'quadratic differences',sorted(B),
      'cubic obstructions',sorted(H))
