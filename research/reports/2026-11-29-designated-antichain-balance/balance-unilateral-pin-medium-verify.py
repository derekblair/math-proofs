#!/usr/bin/env python3
"""Solver-free integer verification of a bounded-baseline pin certificate."""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import json,sys

T=tuple(range(3)); P=tuple(combinations(T,2)); EP=tuple(permutations(T,2))
N=(['c']+[f'l{i}' for i in T]+[f'd{i}{j}' for i,j in EP]+[f'p{i}{j}' for i,j in P]+
   [f'k{i}{j}' for i,j in P]+[f'a{i}' for i in T]+[f'g{i}{j}' for i,j in EP]+[f's{i}{j}' for i,j in EP])
class Vec(tuple):
    def __new__(cls,xs):return super().__new__(cls,xs)
    def __add__(self,o):return Vec(a+b for a,b in zip(self,o))
    def __radd__(self,o):
        if o==0:return self
        return self.__add__(o)
    def __sub__(self,o):return self+(-1)*o
    def __rmul__(self,k):return Vec(k*a for a in self)
V={a:Vec(int(a==b) for b in N) for a in N}; C=V['c']
L={i:V[f'l{i}'] for i in T}; A={i:V[f'a{i}'] for i in T}
D={(i,j):V[f'd{i}{j}'] for i,j in EP}
gamma={(i,j):V[f'g{i}{j}'] for i,j in EP}
lam={(i,j):V[f's{i}{j}'] for i,j in EP}
F={(i,j):V[f'p{min(i,j)}{max(i,j)}'] for i,j in EP}
K={(i,j):V[f'k{min(i,j)}{max(i,j)}'] for i,j in EP}
S={i:C+L[i] for i in T}; Q={i:S[i]+A[i] for i in T}
Q2={(i,j):C+F[i,j]+K[i,j] for i,j in EP}
W={(i,j):S[i]+D[i,j] for i,j in EP}
Z=sum(W.values()); PIN=2*L[2]+sum(D[p] for p in EP if 2 in p)
ROWS=[2*Z-3*sum(W[w[:2]] for w in permutations(T) if w.index(i)<w.index(j)) for i,j in P]
ROWS.append(9*Z-44*PIN)
literal=[]
for i in T:
    j,k=[x for x in T if x!=i]
    literal.extend([F[i,j]+F[i,k]-L[i], D[i,j]+D[i,k]+gamma[i,j]+gamma[i,k]-A[i]])
literal.extend(lam[i,j]+lam[j,i]-K[i,j] for i,j in P)
literal.extend(K[i,j]-D[i,j] for i,j in EP)
HARM=[]
for i in T:
    j,k=[x for x in T if x!=i]
    HARM.extend([(1,D[i,j],D[i,k],S[i]),(2,Q[i],Q2[j,k],C),(3,Q[i],C,S[i]+C)])
    HARM.extend([(2,Q2[i,j],Q2[i,k],C)]*2)
for i,j in P:
    HARM.extend([(1,L[i]-F[i,j],L[j]-F[i,j],C+F[i,j]),(2,Q[i],Q[j],Q2[i,j])])
SOC=[(F[i,j],C,K[i,j]) for i,j in P]+[(L[i],C,A[i]) for i in T]
for i,j in EP:
    SOC.extend([(D[i,j]+K[i,j],A[i],K[i,j]),
                (D[i,j]-K[i,j],lam[i,j],gamma[i,j]),
                (W[i,j]+W[j,i],Q[i],Q[j])])
M=[[0*C for _ in range(7)]for _ in range(7)]
M[0][0]=2*C
for a,(i,j) in enumerate(P,1):
    M[0][a]=M[a][0]=F[i,j];M[a][a]=2*K[i,j]
    M[a][4+i]=M[4+i][a]=D[i,j]-K[i,j]
    M[a][4+j]=M[4+j][a]=D[j,i]-K[i,j]
for i in T:
    j,k=[x for x in T if x!=i]
    M[0][4+i]=M[4+i][0]=L[i]-F[i,j]-F[i,k]
    M[4+i][4+i]=2*(A[i]-D[i,j]-D[i,k])
Scope={(1<<i)|sum(1<<k for k,s in enumerate(P,3) if i in s):(Q[i],S[i]) for i in T}
Scope.update({1<<k:(Q2[s],C+F[s]) for k,s in enumerate(P,3)})
def check(file,maxZ):
    names,descs,tree=json.loads(Path(file).read_text())
    assert names==N
    base=ROWS[:]
    valid=list(dict.fromkeys(literal+[Z-maxZ*C]))
    for typ,*d in descs:
        if typ=='literal':
            i,=d; assert 0<=i<len(valid); base.append(valid[i])
        elif typ=='soc':
            i,p,q=d; assert min(p,q)>0 and 0<=i<len(SOC)
            a,b,c=SOC[i];base.append(p*q*a-p*p*b-q*q*c)
        else:
            assert typ=='psd' and len(d)==1 and len(d[0])==7
            u,=d; assert all(isinstance(x,int) for x in u)
            base.append(sum(-u[i]*u[j]*M[i][j] for i in range(7) for j in range(7)))
    count=Counter(); maxdepth=0; used=set(); minpin=None
    def visit(t,path):
        nonlocal maxdepth,minpin
        maxdepth=max(maxdepth,len(path))
        if len(t)==1:
            w,=t
            assert w and len(set(i for i,m in w))==len(w)
            assert all(isinstance(i,int) and isinstance(m,int) and m>0 for i,m in w)
            assert all(-len(path)<=i<len(base) for i,m in w)
            assert any(i==3 for i,m in w)
            mpin=sum(m for i,m in w if i==3)
            minpin=mpin if minpin is None else min(mpin,minpin)
            a=sum(m*(base[i] if i>=0 else path[-1-i]) for i,m in w)
            assert all(k>=0 for k in a)
            used.update(i for i,m in w if i>=4)
            count['leaves']+=1
            return
        kind,*arg=t[0]
        if kind=='harm':
            i,p,q=arg; assert min(p,q)>0 and 0<=i<len(HARM)
            degree,a,b,c=HARM[i]
            if degree==1:
                cuts=[q*a-p*c,p*b-q*c]
            elif degree==2:
                assert p<q
                cuts=[p*p*a-q*q*c,(q-p)**2*b-q*q*c]
            else:
                assert degree==3 and b==C
                cuts=[q*q*a-p*p*b,p*b-q*c]
            count['harm'+str(degree)]+=1
        else:
            assert kind=='triple'
            d,masks,s,qs=arg
            assert d in (1,2) and len(masks)==len(qs)==3 and len(set(masks))==3
            assert all(k in Scope for k in masks) and (masks[0]&masks[1]&masks[2])==0
            assert s==sum(qs) and min(qs)>0
            power=3-d
            cuts=[q**power*Scope[m][d-1]-s**power*C for m,q in zip(masks,qs)]
            count['triple'+str(power)]+=1
        assert len(cuts)+1==len(t)
        for i,row in enumerate(cuts):
            visit(t[i+1],path+[row])
    visit(tree,[])
    print('M<=',maxZ,dict(count),'depth',maxdepth,'used global cuts',len(used),
          'min pin multiplier',minpin)
if __name__=='__main__':
    if len(sys.argv)>1:
        check(sys.argv[1],int(sys.argv[2]))
    else:
        check(Path(__file__).with_name('balance-unilateral-pin-medium-M21-certificate.json'),21)
