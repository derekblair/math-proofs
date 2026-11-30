from itertools import combinations, permutations, product
from collections import defaultdict
from functools import cache
import sys
V=tuple(range(12))
E=tuple(combinations(V,2))
def move(x,t):return x//3*3+(x+t)%3
def shift(e,t):return tuple(sorted(move(x,t)for x in e))
def fshift(M,t):return tuple(sorted(shift(e,t)for e in M))
def pairings(xs):
 if not xs:yield ();return
 x,*ys=xs
 for i,y in enumerate(ys):
  for M in pairings(ys[:i]+ys[i+1:]):yield ((x,y),)+M
FREE=sorted({min(shift(e,t)for t in range(3))for e in E})
assert len(FREE)==22
I={e:FREE.index(min(shift(e,t)for t in range(3)))for e in E}
ALL=(1<<22)-1
FIX=[]
START=defaultdict(list)
for M in pairings(V):
 mask=sum(1<<i for i in {I[e]for e in M})
 o=min(fshift(M,t)for t in range(3))
 if fshift(M,1)==M:
  assert mask.bit_count()==2
  FIX.append((mask,M))
 elif M==o and mask.bit_count()==6:
  START[mask].append(M)
print('free',len(FREE),'fixed',len(FIX),'start masks',len(START),'starters',sum(map(len,START.values())),file=sys.stderr)
assert len(FIX)==27
fi={M:i for i,(_,M)in enumerate(FIX)}
def mapper(P,S,m):
 return tuple(P[x//3]*3+(m*(x%3)+S[x//3])%3 for x in V)
PHI=[mapper(P,(0,)+S,m)for P in permutations(range(4))for S in product(range(3),repeat=3)for m in (1,2)]
assert len(PHI)==1296
def fm(M,phi):return tuple(sorted(tuple(sorted(phi[x]for x in e))for e in M))
def actF(s,A):return sum(1<<A[i] for i in range(len(FIX)) if s>>i&1)
PF=[tuple(fi[fm(M,p)]for _,M in FIX)for p in PHI]
u=defaultdict(dict)
def fixedpacks(i,n,mask,z):
 if n in (2,5,8):u[n][z]=mask
 if n==8:return
 for j in range(i,len(FIX)):
  b,_=FIX[j]
  if not b&mask:fixedpacks(j+1,n+1,b|mask,z|1<<j)
fixedpacks(0,0,0,0)
def covers(left,D):
 if not left:yield ();return
 for mask in D[left&-left]:
  if mask&left==mask:
   for L in covers(left^mask,D):
    yield (mask,)+L
def solve():
 n=0
 for f,L in sorted(u.items()):
  seen=set();nr=d=c=0
  for s,used in sorted(L.items()):
   if s in seen:continue
   nr+=1
   A=[actF(s,pf)for pf in PF]
   seen.update(A)
   stab=[phi for phi,x in zip(PHI,A)if x==s]
   rem=ALL^used
   bins=defaultdict(list)
   for m in START:
    if m&rem==m:
     for i in range(22):
      if m>>i&1:bins[1<<i].append(m)
   this=set()
   for ms in covers(rem,bins):
    for T in product(*(START[m]for m in ms)):
     d+=1
     T=tuple(sorted(T))
     if T in this:continue
     c+=1;n+=1
     Z=tuple(M for i,(_,M)in enumerate(FIX)if s>>i&1)
     FF=Z+tuple(fshift(M,t)for M in T for t in range(3))
     assert sorted(e for M in FF for e in M)==list(E)
     yield FF
     for phi in stab:
      this.add(tuple(sorted(min(fshift(fm(M,phi),t)for t in range(3))for M in T)))
  print('f',f,'fixed packs',len(L),'fixed pack orbits',nr,'raw covers',d,'normalizer classes',c,file=sys.stderr)
 print('total',n,file=sys.stderr)
if __name__=='__main__':
 for T in solve():
  print(' '.join(str(x)for C in T for e in C for x in e))
