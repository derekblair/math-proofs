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

def chart(z,swap):
    if swap:
        T={3:5,4:6,5:3,6:4}
        z=dict(z,w=[T.get(v,v) for v in z['w']],p=[T.get(v,v) for v in z['p']])
    C=lift(z['w'],(z['w'][0],I))
    assert C[0]==C[-1]
    L=len(C)-1
    assert L in (256,512)
    C=C[:-1]
    P=lift(z['p'],C[z['start']])
    assert len(P)==L+1 and P[-1][0]==C[z['end']][0]
    h=prod(P[-1][1],inv(C[z['end']][1]))
    D=[(i,prod(h,g)) for i,g in C]
    assert D[z['end']]==P[-1]
    S=C+D+P[1:-1]
    assert len(S)==len(set(S))==3*L-1
    Coords=((2,3),(5,),(9,11),(17,19,23),(33,35,37,39,43,47))
    V=[set() for _ in Coords]
    for (v,a),(w,b) in combinations(S,2):
        if v!=w:
            continue
        for i,K in enumerate(Coords):
            values=tuple(a[k]-b[k] for k in K)
            if any(values):
                V[i].add(values if values>(0,)*len(values) else tuple(-v for v in values))
                break
        else:
            raise AssertionError('first difference is absent')
    lows=[gcd(*a) for a in V[0]]+[abs(b[0]) for b in V[1]]
    return lows, [tuple(sorted(reach(v,d))) for d in (3,4,5) for v in sorted(V[d-1])]
badPrimes=set()
def guard(n):
    assert n
    p=2
    while p*p<=n:
        if n%p==0:
            badPrimes.add(p)
            while n%p==0:
                n//=p
        p+=1
    if n!=1:
        badPrimes.add(n)

from fractions import Fraction
from itertools import product, permutations
from pathlib import Path
import json
from math import gcd
X=(1,0);Y=(0,1)
def tm(a,b):return tuple(x*y for x in a for y in b)
def br(a,b):return tuple(x-y for x,y in zip(tm(a,b),tm(b,a)))
c=br(X,Y);d=br(c,X);e=br(c,Y)
a=br(d,X);b=br(d,Y);h=br(e,Y)
L={3:(d,e),4:(a,b,h),5:(br(a,X),br(a,Y),br(c,d),br(b,Y),br(c,e),br(h,Y))}
coord={3:(1,3),4:(1,3,7),5:(1,3,5,7,11,15)}
def solve_linear(A,v):
 n=len(v)
 E=[list(map(Fraction,list(a)+[v[i]]))for i,a in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n)if E[j][i]);E[j],E[i]=E[i],E[j]
  z=E[i][i];E[i]=[a/z for a in E[i]]
  for j in range(n):
   if j!=i:
    z=E[j][i];E[j]=[a-z*b for a,b in zip(E[j],E[i])]
 return [a[-1]for a in E]
def lift_lie(v,k):
 A=[[w[i]for w in L[k]]for i in coord[k]]
 x=solve_linear(A,v)
 r=tuple(sum(a*b for a,b in zip(x,i))for i in zip(*L[k]))
 assert all(t.denominator==1 for t in r)
 return tuple(int(t)for t in r)
def reach(v,k):
 z=lift_lie(v,k);R={z}
 for i in range(k,5):R={br(w,q)for w in R for q in (X,Y)}
 return {tuple(w[i]for i in coord[5])for w in R}
def primitive(v):
 d=gcd(*v)
 if not d:return v
 guard(abs(d))
 if next(x for x in v if x)<0:d=-d
 return tuple(x//d for x in v)
def standard(A):
 steps=[]
 for v in A:
  v=list(v)
  for j,u in steps:
   guard(abs(u[j]))
   v=[a*u[j]-b*v[j]for a,b in zip(v,u)]
   v=list(primitive(v))
  if any(v):
   j=next(i for i,a in enumerate(v)if a)
   steps.append((j,primitive(v)))
 steps.sort()
 for i in range(len(steps)-1,-1,-1):
  j,v=steps[i]
  guard(abs(v[j]))
  for k in range(i):
   a,u=steps[k];steps[k]=(a,primitive(tuple(x*v[j]-y*u[j]for x,y in zip(u,v))))
 return tuple(v for j,v in steps)
def contained(s,t):
 # span(s) subset span(t)
 return standard(s+t)==t
def maxbad(A):
 B=[]
 for a in sorted(set(A),key=lambda a:(len(a),a)):
  if not any(contained(b,a)for b in B):B.append(a)
 return B
def combine(U,V):
 Z=[standard(a+b)for a,b in product(U,V)]
 return maxbad(x for x in Z if len(x)<6)

def finite_rank(p, rows):
    basis=[]
    for r in rows:
        v=[x%p for x in r]
        for j,u in basis:
            v=[(x-y*v[j])%p for x,y in zip(v,u)]
        if any(v):
            j=next(i for i,x in enumerate(v)if x)
            q=pow(v[j],-1,p)
            basis.append((j,tuple(x*q%p for x in v)))
    basis.sort()
    for i in range(len(basis)-1,-1,-1):
        j,w=basis[i]
        for k in range(i):
            a,v=basis[k]
            basis[k]=(a,tuple((x-v[j]*y)%p for x,y in zip(v,w)))
    return tuple(v for j,v in basis)

def finite_cover(p, U, order):
    def r(rows):return finite_rank(p, rows)
    def minimal(sets):
        B=[]
        for z in sorted(set(sets),key=lambda z:(len(z),z)):
            if not any(r(b+z)==z for b in B):
                B.append(z)
        return B
    S=[()]
    for i,s in order:
        low,raw=U[i,bool(s)]
        assert all(v%p for v in low)
        D=minimal(r(x) for x in raw)
        Z={r(a+b)for a,b in product(S,D)}
        S=minimal(z for z in Z if len(z)<6)
    assert not S, (p,S)

for d in (3,4,5):
    M=[[w[i]for w in L[d]]for i in coord[d]]
    det=0
    for v in permutations(range(len(M))):
        w=(-1)**sum(v[i]>v[j]for i in range(len(v))for j in range(i+1,len(v)))
        for i,j in enumerate(v): w*=M[i][j]
        det+=w
    assert abs(det)==1

U0=json.loads(Path(__file__).with_name('charts.json').read_text())
extra=json.loads(Path(__file__).with_name('exceptions.json').read_text())
U0.extend(extra['charts'])
U={(i,s):chart(z,s)for i,z in enumerate(U0)for s in (False,True)}

schedule=[(0,False),(1,True),(2,False),(0,True),(1,False),(2,True)]
A=[()]
for i,s in schedule:
    low,raw=U[i,s]
    for k in low:guard(k)
    A=combine(A,maxbad(standard(b)for b in raw))
    clauses=raw
    print(i,s,len(clauses),len(A),[len(a)for a in A])
assert not A
print('potential exceptions:', sorted(badPrimes))
F={r['p']:r['order']for r in extra['finite']}
assert badPrimes-{2,3,5,7} <= set(F)
for p,order in sorted(F.items()):
    finite_cover(p,U,order)
    print('finite rank replay passed:',p)
