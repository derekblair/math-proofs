import json
from math import gcd
from itertools import product,combinations,permutations
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path
root=Path(__file__).resolve().parent
base=root.parent/'erdos-gyarfas-petersen-graded-nonregular-transfer'/'proof_verify.py'
if not base.exists():base=root.parent/'proof_verify.py'
G=run_path(str(base));E=G['E'];mul=G['mul'];inv=G['inv'];grade=G['grade'];step=G['step']
I=(0,1)+(0,)*14
zero=(0,)*16
@lru_cache(maxsize=None)
def powers_of_exp(x):
    a=list(zero)
    j=1
    for i in range(1,4):
        j=2*j+x;a[j]=F(1,[1,1,2,6][i])
    return tuple(a)
EXP={1:I,2:powers_of_exp(0),3:powers_of_exp(1)}
for i in range(4,16):
    EXP[i]=mul(EXP[i>>1],EXP[2+(i&1)])
@lru_cache(maxsize=10000)
def logcoords(w):
    u=tuple(sum(w[i]*EXP[i][j]for i in range(1,16))-(j==1)for j in range(16))
    z=mul(u,u);r=mul(z,u)
    a=tuple(F(x)-F(y,2)+F(t,3)for x,y,t in zip(u,z,r))
    return (a[2],a[3],a[5],-a[9],a[11])
def loadword(w):
    g=I;T=[]
    for a,b in zip(w,w[1:]):
        T.append((a,g));g=step(g,E[a,b])
    assert g==I and len(T) in (32,64,128)
    R={};V=set()
    for _,g in T:R[g]=inv(g)
    for (a,x),(b,y) in combinations(T,2):
        if a==b:
            z=mul(y,R[x])
            if z==I:return None
            V.add(min(z,mul(x,R[y])))
    blocks=[[]for _ in (1,2,3)]
    for v in sorted(V):blocks[grade(v)-1].append(logcoords(v))
    return blocks

def modulo(x,p):
    x=F(x);return x.numerator*pow(x.denominator,-1,p)%p

def projected(w,p):
    return [tuple(tuple(modulo(x,p)for x in v)for v in C)for C in w]

def case(P,Q,L,C,p):
    a,b=C
    if any(not(x or y)for x,y,_,_,_ in Q[0]):return False
    if any(not c for _,_,c,_,_ in Q[1]):return False
    if any((a*d+b*e)%p==0 for _,_,_,d,e in Q[2]):return False
    grade2=len(Q[1])
    if not L:return grade2<p
    x0,y0=L
    J=[i for i,(x,y,_,_,_) in enumerate(Q[0])if (x*y0-y*x0)%p==0]
    L0=(x0*a+y0*b)%p
    # Existing coarse test handles many directions without conditioning.
    if 2*len(J)+(grade2 if not L0 else 0)<p:return True
    if not J:return grade2<p
    # Use one actual stabilizing degree-one discrepancy as a pivot if any exists.
    # If none exists for the tested orbit, the grade-two union alone suffices.
    if grade2>=p:return False
    D0=P[0][J[0]]
    x,y=(int(t)for t in D0[:2]);k=gcd(x,y)*(1 if (x,y)>(0,0)else -1)
    u,v=x//k,y//k
    A=[]
    for j in J:
        x,y,c,d,e=P[0][j]
        if x*v!=y*u:return False
        k=x/u if u else y/v
        if not modulo(k,p):return False
        A.append(tuple(modulo(z/k,p)for z in (c,d,e)))
    # Choose x or y as a transverse conjugating element.
    qx,qy=(1,0)if v%p else (0,1)
    dq=(qx*v-qy*u)%p
    aq=(qx*a+qy*b)%p
    def probes(c,d,e):
        return [((c+dq*t)%p,(a*d+b*e-aq*(t*c+dq*t*t*pow(2,-1,p)))%p)for t in range(p)]
    B=[probes(c,d,e)for c,d,e in A]
    # If H has no unit degree-two part, a normalized difference is permitted
    # only when its commutator coefficient matches the pivot modulo p.
    for c0,d0,e0 in A:
        if not any(all(row[t][0]!=c0 for row in B)for t in range(p)):return False
    if L0:return True
    # Otherwise take a degree-two lift Z+R in H. Evaluate its central offset
    # under the chosen functional (R can be arbitrary modulo p).
    for c0,d0,e0 in A:
      f0=(a*d0+b*e0)%p
      for R in range(p):
        for t in range(p):
          if any((f-f0-(c-c0)*R)%p==0 for c,f in (row[t]for row in B)):continue
          if any((a*d+b*e-c*t*aq-c*R)%p==0 for _,_,c,d,e in Q[1]):continue
          break
        else:return False
    return True

if __name__=='__main__':
    data=json.loads((root/'atlas.json').read_text())
    for ptext,W in sorted(data.items(),key=lambda k:int(k[0])):
        p=int(ptext)
        dirs=[(1,j)for j in range(p)]+[(0,1)]
        A=[loadword(w)for w in W]
        assert all(x is not None for x in A)
        Q=[(P,projected(P,p))for P in A]
        for L,C in product([None]+dirs,dirs):
            assert any(case(P,G,L,C,p)for P,G in Q),(p,L,C)
        print(p,len(W),(p+1)*(p+2),'finite Lie cases')
