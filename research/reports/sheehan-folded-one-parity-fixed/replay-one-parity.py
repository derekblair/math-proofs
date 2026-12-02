from itertools import permutations
from collections import Counter
def cover(p,S):
 n=len(p);I={p[i] for i in S}
 cuts=[]
 for T in (S,I):
  C=set();k=0
  while k<n:
   if k not in T:k+=1;continue
   if k+1 not in T:return False
   C.add(k);k+=2
  cuts.append(C)
 F=list(range(2*n))
 def find(i):
  while F[i]!=i:i=F[i]
  return i
 def edge(i,j):
  u,v=find(i),find(j)
  if u==v:return False
  F[u]=v;return True
 for a in range(2):
  for i in range(n-1):
   if i not in cuts[a] and not edge(a*n+i,a*n+i+1):return False
 for i in S:
  if not edge(i,n+p[i]):return False
 return find(0)!=find(n)
from random import Random
def choose(p):
 n=len(p)
 moved=[i for i in range(n) if p[i]!=i]
 assert moved and len({i%2 for i in moved})==1
 orb={};cycles=[]
 for i in moved:
  if i in orb:continue
  L=[];x=i
  while x not in orb:
   L.append(x);orb[x]=len(cycles);x=p[x]
  cycles.append(sorted(L))
 gap,x,y=min((b-a,a,b) for L in cycles for a,b in zip(L,L[1:]))
 secondary={orb[z] for z in range(x+2,y,2) if z in orb}
 assert orb[x] not in secondary
 assert len(secondary)==sum(z in orb for z in range(x+2,y,2))
 O=set(range(x+2,y,2))
 z=y
 while z!=x:O.add(z);z=p[z]
 for t in secondary:O.update(cycles[t])
 E=set(range(x+1,y,2))|{z+1 for z in O if z<x}|{z-1 for z in O if z>y}
 S=O|E
 assert p[x] in moved and x not in O and y in O
 assert {p[i] for i in S}==((S-{y})|{x})
 assert all(0<=i<n for i in S)
 return S,len(secondary),gap
def mk(n,I,J):
 p=list(range(n))
 for i,j in zip(I,J):p[i]=j
 return p
def check(p):
 if not any(i!=j for i,j in enumerate(p)):return False,0
 S,c,d=choose(p)
 assert S and cover(p,S),(p,sorted(S))
 return True,c
nExact=0;hardExact=0
for r in range(2,9):
 for size,par in [(2*r-1,0),(2*r,0),(2*r,1),(2*r+1,1)]:
  I=list(range(par,size,2))
  assert len(I)==r
  for J in permutations(I):
   if all(x==y for x,y in zip(I,J)):continue
   ok,h=check(mk(size,I,J));assert ok;nExact+=1;hardExact+=h>0
print('literal exhaustive one-parity witnesses',nExact,'including',hardExact,'with nonempty secondary-detour set',flush=True)
R=Random(172);nRand=0;maxSecondary=0
for _ in range(18000):
 n=R.randint(5,200);P=R.randrange(2);I=list(range(P,n,2));J=I.copy();R.shuffle(J)
 p=mk(n,I,J);ok,h=check(p);nRand+=ok;maxSecondary=max(maxSecondary,h)
# Hard interleaving: disjoint transpositions between left and right halves,
# no two consecutive moved labels share an orbit at all.
for r in range(2,100):
 n=4*r-1;I=list(range(0,n,2));p=mk(n,I,I[r:]+I[:r])
 ok,h=check(p);assert ok and h==r-1
 maxSecondary=max(maxSecondary,h)
# Unbounded-form family whose all-but-one masks fail at order 21.
p=[10,1,18,3,20,5,14,7,16,9,2,11,4,13,0,15,6,17,12,19,8]
S,_,_=choose(p);assert cover(p,S) and len(S)<20
print('random',nRand,'plus 98 deliberately interleaved families; max secondary',maxSecondary,'order-21 mask',sorted(S))
