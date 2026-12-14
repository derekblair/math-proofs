from itertools import combinations
from functools import cache
from collections import Counter
import random

@cache
def E(d,k):
 if d==0:return 0
 return max(E(d-1,a)+E(d-1,k-a)+min(a,k-a) for a in range(max(0,k-(1<<(d-1))),min(k,1<<(d-1))+1))
def cubeedge_count(V,d):
 return sum((u^(1<<j)) in V for u in V for j in range(d) if not (u>>j&1))
e=[E(6,k) for k in range(10)]
assert e==[0,0,1,2,4,5,7,9,12,13]
assert e==[cubeedge_count(set(range(k)),6) for k in range(10)]
def parts(n,m=9):
 if n==0:yield ()
 for j in range(min(n,m),1-1,-1):
  for tail in parts(n-j,j):yield (j,)+tail
roster=set()
for p in parts(9):
 if len(p)>7:continue
 r=sum(x%2 for x in p); b=sum(e[x] for x in p); adj=3 if len(p)>=3 else int(len(p)==2)
 if b+adj>=11:roster.add((r,p,b))
assert roster=={(1,(9,),13),(1,(8,1),12),(1,(7,2),10),(1,(6,2,1),8),(1,(4,4,1),8),(3,(7,1,1),9)}
print('direction profiles',sorted(roster))
assert cubeedge_count(set(range(64)),6)==192

def neighbors(n,d):return [n^(1<<i) for i in range(d)]
def A(x,d):
 out=0
 while x:
  b=x&-x;x^=b
  for v in neighbors(b.bit_length()-1,d):out^=1<<v
 return out

def aff(d,r,z):
 m=1<<(d-1); msk=(1<<m)-1;r0=r&msk;r1=r>>m
 if A(r0,d-1)!=r1:return set()
 S=set()
 for j in range(z//2+1):
  for sub in combinations(range(m),j):
   x=sum(1<<i for i in sub)
   for a,b in ((x,r0^A(x,d-1)),(r1^A(x,d-1),x)):
    w=a|(b<<m)
    if w.bit_count()==z:S.add(w)
 return S

literal={}
for z in range(1<<16):
 literal.setdefault((A(z,4),z.bit_count()),set()).add(z)
for r in sorted({r for r,n in literal}):
 for n in range(8):assert aff(4,r,n)==literal.get((r,n),set())
assert not aff(4,1,6)
rng=random.Random(3029)
for _ in range(8):
 z=rng.randrange(5,10);w=sum(1<<i for i in rng.sample(range(64),z));rhs=A(w,6)
 assert w in aff(6,rhs,z)
 assert all(x.bit_count()==z and A(x,6)==rhs for x in aff(6,rhs,z))
print('affine Q4 entire reachable syndrome oracle',len(literal),'plus 8 planted Q6')
E7=[(u,u^(1<<i)) for u in range(128) for i in range(7) if not(u>>i&1)]
Q7=[(u,i,j) for u in range(128) for i in range(7) for j in range(i+1,7) if not(u>>i&1) and not(u>>j&1)]
pair=lambda u,v:tuple(sorted((u,v)))
def cofaces(C):
 return {(u,i,j) for u,i,j in Q7 if sum(pair(x,y) in C for x,y in [(u,u^(1<<i)),(u,u^(1<<j)),(u^(1<<i),u^(1<<i)^(1<<j)),(u^(1<<j),u^(1<<i)^(1<<j))])%2}
def check(C,D,U,S):
 F0=U|S;F1=U|(D-S);F=set((u,i,j) for u,i,j in F0)|set((u+128,i,j) for u,i,j in F1)|{(u,(u^v).bit_length()-1,7) for u,v in C}
 assert len(F)==len(C)+len(D)+2*len(U)
 inc=lambda T,k:sum(k in (i,j) for u,i,j in T)
 for j in range(7):
  x=sum(u^v==1<<j for u,v in C)
  assert inc(F,j)==x+inc(D,j)+2*inc(U,j)
 assert sum(inc(F,j) for j in range(8))==2*len(F)
for _ in range(96):
 C=set(rng.sample(E7,9));D=cofaces(C);U=set(rng.sample(sorted(set(Q7)-D),5));S=set(rng.sample(sorted(D),len(D)//2))
 check(C,D,U,S)
C={(u,u^64) for u in range(9)};D=cofaces(C);assert len(D)==28;U=set(sorted(set(Q7)-D)[:2]);check(C,D,U,set())
assert len(C)+len(D)+2*len(U)==41
print('coface tests 96 arbitrary 1 exact E=41 synthetic')
