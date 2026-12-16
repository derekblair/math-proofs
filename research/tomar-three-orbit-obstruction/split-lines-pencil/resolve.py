from active import *
from itertools import permutations
import json

def activated():
 A=[ortho(i)for i in range(3)]
 Y0=[]
 for r in product(*(range(len(Y[m]))for m in (0,1,2,4))):
  R=dict(zip((0,1,2,4),r));R.update({m:0 for m in (3,5,6)})
  if all(any(all(R[m]==j for m,j in row.items()) for row in Z)for Z in A):
   Y0.append((R,tuple(sorted(C for m,q in R.items()for C in Y[m][q]))))
 return Y0

def auto_maps():
 I={t:i for i,t in enumerate(T)}
 for order in permutations(range(3)):
  for sign in product((1,2),repeat=3):
   for shift in P:
    a=[coords[tuple(((sign[i]*p[order[i]]+shift[i])%3)for i in range(3))]for p in P]
    yield [I[tuple(sorted(a[x]for x in t))]for t in T]
def origDir(t):
 a,b=map(P.__getitem__,t[:2])
 x=tuple((u-v)%3 for u,v in zip(a,b))
 return x if next(q for q in x if q)==1 else tuple(2*q%3 for q in x)
def orbit(A,g):
 return {tuple(sorted(tuple(sorted(p[x]for x in D))for D in A))for p in g}
def pairBits(cls):
 return sum(1<<(117*a+b)for row in cls for a,b in combinations(sorted(row),2))
def actual(B,i):
 m=[s for s in range(117)if not sig[s]>>i&1]
 O={x:j for j,C0 in enumerate(B)for x in C0}
 H=[C0 for C0 in C if all(not sig[x]>>i&1 for x in C0)and len({O[x]for x in C0})==9]
 P=list(F.split(m,H))
 return len(H),[(A,pairBits(A))for A in P]
def omitMasks(B):
 return [sum(1<<j for j,D in enumerate(B)if sig[D[0]]>>i&1)for i in range(3)]
def main():
 A=activated();live=dict((B,R)for R,B in A)
 assert len(live)==28
 M=list(auto_maps());assert len(M)==1296
 N=Counter()
 for key in list(live):
  if key not in live:continue
  Z=orbit(key,M)
  assert Z<=live.keys()
  print('orbit',len(Z),'representative',live[key],flush=True)
  for j in Z:live.pop(j)
  nat=all(len({origDir(T[i])for i in g})==1 for g in key)
  if nat:
   print('natural control: use Tomar Prop 4.6 only for this orbit, no claim exhaustive replay',flush=True);continue
  P=[actual(key,i)for i in range(3)]
  print('raw candidates,solutions',[(a,len(b))for a,b in P],flush=True)
  # compatibility by used pairs encoded in a bitset
  P=[X for a,X in P]
  adj01=[{j for j,(Q,p2)in enumerate(P[1])if not(p&p2)}for _,p in P[0]]
  adj02=[{j for j,(Q,p2)in enumerate(P[2])if not(p&p2)}for _,p in P[0]]
  adj12=[{j for j,(Q,p2)in enumerate(P[2])if not(p&p2)}for _,p in P[1]]
  print('pair counts',*map(lambda vv:sum(map(len,vv)),(adj01,adj02,adj12)),flush=True)
  for i,R in enumerate(adj01):
   for j in R:
    both=adj02[i]&adj12[j]
    if both:
     k=min(both)
     W=dict(parallel=[[T[x]for x in r]for r in key],orthogonal=[[[T[x]for x in row]for row in P[z][a][0]]for z,a in enumerate((i,j,k))],masks=omitMasks(key))
     open('TRIANGLE.json','w').write(json.dumps(W,separators=(',',':')))
     print('TRIANGLE FOUND',len(Z),i,j,k)
     return
  print('no triangle in orbit',len(Z),flush=True)
if __name__=='__main__':main()
