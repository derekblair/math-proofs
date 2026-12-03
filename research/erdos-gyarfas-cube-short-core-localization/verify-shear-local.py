#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
from math import gcd
import json
import runpy
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form

D=Path(__file__).resolve().parent
C=json.loads((D/'shear-local.json').read_text())
helper=next(p for p in (D.parent/'erdos-gyarfas-modular-sign-unipotent'/'verify.py',D.parent/'modular-sign-unipotent'/'verify.py') if p.is_file())
H=runpy.run_path(str(helper))
ID,mul,inv,exceptional,works,primes=(H[k] for k in ('ID','mul','inv','exceptional','works','primes'))

def theta(a,b):
    U=list(range(2,a+1));V=list(range(a+1,a+b))
    return [0,*U,1,0],[0,*V,1,0],(U[-1],1),(V[-1],1)
def barbell(a,b):
    return list(range(a))+[0],[0]+list(range(a,a+b))+[a,0],(a-1,0),(a+b-1,a)
SH={'t135':theta(3,5),'t153':theta(5,3)}

def trace(W,U,V,alphabet,to_inverse):
    for v in (U,V):
        assert v and set(v)<=set(alphabet)
        assert all(v.count(a)==v.count(to_inverse(a)) for a in alphabet)
    neg=lambda w:[to_inverse(a) for a in reversed(w)]
    L=[0]
    for x in U+V+neg(U)+neg(V):
        for y in W[x][1:]:
            if len(L)>1 and L[-2]==y:L.pop()
            else:L.append(y)
    while len(L)>=4 and L[1]==L[-2]:L=L[1:-1]
    n=len(L)-1
    assert L[0]==L[-1] and n>0 and not n&(n-1)
    return L

def wanted(k,m,t,s):return k in SH
expected_local={(k,m,t) for k in SH for m,t in product(range(2),repeat=2) if wanted(k,m,t,0)}
assert {(c['shape'],c['mode'],c['t'])for c in C['local']}==expected_local
for row in C['local']:
    k,mode,t=(row[c] for c in ('shape','mode','t'));X,Y,g,h=SH[k]
    A={}
    def put(x,y,a):A[x,y]=a;A[y,x]=inv(a)
    for v in (X,Y):
        for x,y in zip(v,v[1:]):put(x,y,ID)
    put(*g,(0,0,0,1,0 if mode else 1,0));put(*h,(0,0,1,t,1 if mode else 0,0 if mode else 1))
    profiles=[]
    for U,V in row['words']:
        W={0:X,1:Y,3:X[::-1],4:Y[::-1]}
        L=trace(W,U,V,W,lambda a:(a+3)%6)
        F=defaultdict(list);q=ID
        for a,b in zip(L,L[1:]):F[a,q[3]].append(q);q=mul(q,A[a,b])
        assert q==ID
        Xs,Ps=set(),set()
        for Q in F.values():
            for q,r in combinations(Q,2):
                x,z,y,_,a,b=(c-d for c,d in zip(q,r))
                if y:Xs.add(abs(y))
                else:
                    assert (x,z,a,b)!=(0,0,0,0)
                    Ps.add(((a,b),(x,z)))
        profiles.append((len(L)-1,Xs,Ps))
    (A,P),(B,Q)=[exceptional(mode,X,Z) for _,X,Z in profiles]
    assert not A&B
    R=P|Q
    for x,y in product(A,B):R|=primes(x.numerator*y.denominator-y.numerator*x.denominator)
    assert all(any(works(L,p,v)for L in profiles) for p in R if p>=5 for v in ([0] if mode else range(p)))

def prefix_difference(A,L):
    g=ID
    B=defaultdict(list)
    for a,b in zip(L,L[1:]):
        B[a,g[3]].append(g);g=mul(g,A[a,b])
    assert g==ID
    return [tuple(x-y for x,y in zip(a,b))for T in B.values() for a,b in combinations(T,2)]

def frame(H,m,t):
    X,Y,q,h=SH[H]
    A={}
    def put(a,b,g):A[a,b]=g;A[b,a]=inv(g)
    for W in (X,Y):
        for a,b in zip(W,W[1:]):put(a,b,ID)
    put(*q,(0,0,0,1,0 if m else 1,0))
    put(*h,(0,0,1,t,1 if m else 0,0 if m else 1))
    return X,Y,A

def normalized(g,h,n,c):
    x,z,y,e,u,v=g
    b=x+h*z
    if c:return ((y+c*(n//3)*b)%n,e,(u+h*v)%3)
    return (b%3,y%n,e,(u+h*v)%3)

P=[(3,0),(9,0),(9,1),(9,2),(27,0)]
expected3={(k,m,t,s,n,c)for k in SH for m,t in product(range(2),repeat=2) for s in ([0] if m else range(3)) if wanted(k,m,t,s) for n,c in P}
done=set()
control_count=[0,0]
for z in C['three']:
    k,m,t,s,n,c=(z[a]for a in ('shape','mode','t','s','order','coef'))
    key=k,m,t,s,n,c
    assert key in expected3 and key not in done
    done.add(key)
    X,Y,A=frame(k,m,t)
    if z.get('w'):
        W={0:X,1:Y,3:X[::-1],4:Y[::-1]}
        L=trace(W,*z['w'],W,lambda a:(a+3)%6)
        Q=prefix_difference(A,L)
        cs=[c]
        if n==27:
            assert max(abs(t[2])for t in Q)<9
            cs=[0,1,2]
        for a in cs:
            for g in Q:
                F=normalized(g,s,n,a)
                assert any(F)
        control_count[0]+=1
        continue
    ell,paths=z['ell'],z['paths']
    assert n in (3,9) and ell in (8,16,32,64) and len(paths)==6
    branch={0:(paths[0][0],ID)}
    used={(branch[0][0],normalized(ID,s,n,c))}
    for (a,b),W in zip(combinations(range(4),2),paths):
        x,g=branch[a];assert W[0]==x and len(W)==ell+1
        T=[]
        for u,v in zip(W,W[1:]):
            g=mul(g,A[u,v]);T.append((v,normalized(g,s,n,c)))
        if b in branch:
            x,h=branch[b];assert T[-1]==(x,normalized(h,s,n,c))
        else:
            assert T[-1] not in used
            branch[b]=(W[-1],g)
            used.add(T[-1])
        inside=set(T[:-1])
        assert len(inside)==ell-1 and not (inside&used)
        used.update(inside)
    assert len(used)==4+6*(ell-1)
    control_count[1]+=1
assert done==expected3, sorted(expected3-done)
print(len(expected_local), "local shape/angle cases at p≥5;",len(expected3),"p=3 classes",control_count,"direct/uniform.")
