from itertools import combinations, product
from collections import defaultdict
EDGES=tuple(combinations(range(12),2))
I={e:k for k,e in enumerate(EDGES)}
def mv(x,k):return (x//5)*5+(x+k)%5 if x<10 else x
def shift(e,k):return tuple(sorted(mv(x,k)for x in e))
def F(S,k):return tuple(sorted(shift(e,k)for e in S))
FIX=tuple((x,x+5)for x in range(5))+((10,11),)
def pairings(xs):
 if not xs:yield ();return
 x,*ys=xs
 for k,y in enumerate(ys):
  if (x,y) in FIX:continue
  for S in pairings(ys[:k]+ys[k+1:]):yield ((x,y),)+S
classes=sorted({min(shift(e,k)for k in range(5))for e in EDGES if e not in FIX})
assert len(classes)==12
cl={e:classes.index(min(shift(e,k)for k in range(5))) for e in EDGES if e not in FIX}
FO=defaultdict(list)
for S in pairings(list(range(12))):
 mask=sum(1<<x for x in {cl[e]for e in S})
 if mask.bit_count()==6 and min(F(S,k)for k in range(5))==S:FO[mask].append(S)

ALL=2**12-1
D={}
for M,A in FO.items():
 N=ALL^M
 if M<N:
  for a,b in product(A,FO.get(N,[])):
   key=tuple(sorted((a,b)))
   D[key]=(a,b)
ns=[]
def action(x,k,a,s,t):
 if x>=10:return x^t
 return ((x//5)^s)*5+(a*(x%5)+k)%5
for a in range(1,5):
 for s,t in product(range(2),repeat=2):
  ns.append({e:tuple(sorted(action(x,0,a,s,t)for x in e))for e in EDGES})
def normal(S,phi):
 return min(F(tuple(sorted(phi[e]for e in S)),k)for k in range(5))
def canonical(T):
 return min(tuple(sorted(normal(S,phi)for S in T))for phi in ns)
DS=sorted({canonical(T)for T in D})
def expand(T):
 return (FIX,)+tuple(F(S,k)for S in T for k in range(5))
if __name__=='__main__':
 print(len(classes),sum(map(len,FO.values())), len(D),len(DS))
 for T in DS:
  M=expand(T)
  assert sorted(e for C in M for e in C)==list(EDGES)
  print(' '.join(str(x)for C in M for e in C for x in e))
