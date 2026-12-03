from itertools import combinations
from math import gcd
from pathlib import Path
import json

I=(0,1)+(0,)*62
E={}
for a,g in [((0,2,1),0),((0,3,4,1),1),((0,5,6,1),2)]:
    for i,(v,w) in enumerate(zip(a,a[1:])):
        E[v,w]=g if i==0 else 0
        E[w,v]=-E[v,w]

def prod(a,b):
    out=[0]*64
    for j in range(1,64):
        for k in range(j.bit_length()):
            out[j]+=a[j>>k]*b[(1<<k)+(j&((1<<k)-1))]
    return tuple(out)

def inv(g):
    delta=tuple(a-b for a,b in zip(I,g))
    cur=h=I
    for _ in range(5):
        cur=prod(cur,delta)
        h=tuple(a+b for a,b in zip(h,cur))
    assert prod(g,h)==prod(h,g)==I
    return h

def gen(g):
    a=list(I)
    if g:
        j=1
        for k in range(1,2 if g>0 else 6):
            j=2*j+abs(g)-1
            a[j]=1 if g>0 or k%2==0 else -1
    return tuple(a)

def lift(word,start):
    assert word[0]==start[0]
    out=[start]
    for a,b in zip(word,word[1:]):
        out.append((b,prod(out[-1][1],gen(E[a,b]))))
    return out

z=json.loads(Path(__file__).with_name('chart.json').read_text())
C=lift(z['w'],(z['w'][0],I))
assert C[0]==C[-1] and len(C)==257
C=C[:-1]
P=lift(z['p'],C[z['start']])
assert len(P)==257 and P[-1][0]==C[z['end']][0]
h=prod(P[-1][1],inv(C[z['end']][1]))
D=[(i,prod(h,g)) for i,g in C]
assert D[z['end']]==P[-1]
S=C+D+P[1:-1]
assert len(S)==len(set(S))==767
V=set()
for (v,a),(w,b) in combinations(S,2):
    if v==w:
        V.add(gcd(*(x-y for x,y in zip(a,b))))
assert V=={1}
print('767 sites; all same-base difference gcds:', sorted(V))
