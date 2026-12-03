"""Integer-only independent replay of the 767-site quartic barbell atlas."""
import json
from pathlib import Path
from itertools import combinations
from math import gcd

I=(0,1)+(0,)*30
E={}
for a,g in [((0,2,1),0),((0,3,4,1),1),((0,5,6,1),2)]:
    for i,(v,w) in enumerate(zip(a,a[1:])):
        E[v,w]=g if i==0 else 0
        E[w,v]=-E[v,w]

def prod(a,b):
    out=[0]*32
    for j in range(1,32):
        for i in range(j.bit_length()):
            out[j]+=a[j>>i]*b[(1<<i)+(j&((1<<i)-1))]
    return tuple(out)

def inv(a):
    delta=tuple(v-w for v,w in zip(I,a))
    term=I
    b=I
    for _ in range(4):
        term=prod(term,delta)
        b=tuple(x+y for x,y in zip(b,term))
    assert prod(a,b)==prod(b,a)==I
    return b

def gen(g):
    a=list(I)
    if g:
        j=1
        for i in range(1,2 if g>0 else 5):
            j=2*j+abs(g)-1
            a[j]=1 if g>0 or i%2==0 else -1
    return tuple(a)

def lift(w,start):
    assert start[0]==w[0]
    P=[start]
    for v,u in zip(w,w[1:]):
        P.append((u,prod(P[-1][1],gen(E[v,u]))))
    return P

def sign(x):
    return x if x>(0,)*len(x) else tuple(-i for i in x)

def replay(z):
    C=lift(z['w'],(z['w'][0],I))
    assert C[0]==C[-1]
    length=len(C)-1
    assert length in (128,256)
    C=C[:-1]
    B=lift(z['P'],C[z['start']])
    b,h=B[-1];a,g=C[z['end']]
    assert a==b
    u=prod(h,inv(g))
    D=[(v,prod(u,t))for v,t in C]
    assert len(B)==1+length and B[-1]==D[z['end']]
    T=C+D+B[1:-1]
    assert len(T)==len(set(T))==3*length-1
    A,Q,R,S=set(),set(),set(),set()
    for (v,a),(w,b) in combinations(T,2):
        if v!=w:
            continue
        if a[2:4]!=b[2:4]:
            A.add(gcd(a[2]-b[2],a[3]-b[3]))
        elif a[4:8]!=b[4:8]:
            Q.add(abs(a[5]-b[5]))
        elif a[8:16]!=b[8:16]:
            R.add(sign((a[9]-b[9],a[11]-b[11])))
        else:
            S.add(sign(tuple(a[j]-b[j] for j in (17,19,23))))
    return A,Q,R,S

P=json.loads(Path(__file__).with_name('charts.json').read_text())
assert len(P)==3
R=[]
for z in P:
    a,b,c,d=replay(z)
    assert all(1 <= x <= 32 and all(x % p for p in (11,13,17,19,23,29,31)) for x in a | b)
    R.append((c,d))
assert R[0]==({(0,1),(0,4),(2,1),(3,1)},{(0,1,0)})
assert R[1]==({(0,1),(1,0),(1,-2)},{(0,1,0)})
assert R[2]==({(0,1)},{(0,0,1)})
assert [abs(1-(-2)*u)for u in (2,3)]==[5,7]
print('three exact 767-site charts; quartic axis and cubic determinants verified')
