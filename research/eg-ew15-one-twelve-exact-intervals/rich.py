from pathlib import Path
from collections import defaultdict,Counter
from functools import cache
from itertools import accumulate,combinations
from csp import DOM,Z,WORDS,pairmode,rowmode,test
import sys
RX=defaultdict(set)
for l in Path('SIGNATURES.log').read_text().splitlines():
 sig,w,*q=l.split();assert sig=='SIG' and w.count('Z')==1
 R=tuple(map(int,q));assert len(R)==11
 RX[R].add(tuple(1<<'5679XYZ'.index(x) for x in w))
RX={R:tuple(sorted(A)) for R,A in RX.items()}
@cache
def ordinary(mode,spans):
 return tuple(w for w in WORDS[mode] if Z not in w and all(x&DOM[r] for x,r in zip(w,spans)))
def prepare(G,with_pairs=True):
 B=tuple(accumulate((0,)+G[:-1]))
 assert len(B)==15 and len({x%15 for x in B})==15
 I=tuple(next(j for j,(a,g) in enumerate(zip(B,G)) if (i-a)%30<g) for i in range(30))
 def e(i,s):return I[(i+15*s)%30]
 def side(i):return int(i%30 in B)
 K=[]
 for i in range(15):
  s=side(i)
  assert e(i-1,s)==e(i,s) and e(i-1,1-s)!=e(i,1-s)
  J=(e(i-1,s),e(i-1,1-s),e(i,1-s),e(i-2,1-side(i-1)),e(i+1,1-side(i+1)))
  inc=set(e(j,k) for j in (i-2,i-1,i,i+1) for k in (0,1) if (j,k) not in ((i-2,side(i-1)),(i+1,side(i+1))))
  assert set(J)==inc and len(J)==len(inc)==5
  mode=(s==side(i-1))+2*(s==side(i+1))
  R=tuple((B[j]-i+1+6)%15-6 for j in J)
  V=tuple(a+G[j] for a,j in zip(R,J))
  req=((0,2),(0,1),(1,2),(0,0),(2,2))
  assert all(-6<=a<=x<=y<=b<=8 for a,b,(x,y) in zip(R,V,req))
  assert V[3]==0 and R[4]==2
  assert mode==(R[0]<=-1)+2*(V[0]>=3)
  # Independent check: each face's signed positions are exactly that cut run
  # as projected onto the rim and shifted to center coordinates 0,1,2.
  for a,b,j in zip(R,V,J):
   assert {(z+i-1)%15 for z in range(a,b+1)}=={z%15 for z in range(B[j],B[j]+G[j]+1)}
  P=tuple(x for ab in zip(R,V) for x in ab)
  K.append((J,ordinary(mode,tuple(G[j] for j in J)),RX.get((mode,)+P,()),mode,P))
 return tuple(K),tuple(((i,j),pairmode(G[i],G[j],(B[j]-B[i])%15)) for i,j in combinations(range(15),2)) if with_pairs else ()
def scope(G,K,P,mark,cap=1):
 T=[];n=sum(mark in J for J,*_ in K)
 for J,base,rich,mode,P0 in K:
  if mark in J:
   u=J.index(mark)
   rows=tuple(w for w in rich if w[u]==Z)
  else:rows=base
  if not rows:return 'empty_quintet',0,0,0,None,n
  T.append((J,rows))
 for J,R in P:
  if not R:return 'empty_pair',0,0,0,None,n
  T.append((J,R))
 s,a,b,c,d=test(G,T,mark,cap)
 if s=='survives':assert all(tuple(d[i] for i in J) in W for J,W in T)
 return s,a,b,c,d,n
if __name__=='__main__':
 shard,mod=map(int,sys.argv[1:3])
 counts=Counter()
 for k,l in enumerate(Path('breaks.txt').read_text().splitlines()):
  if k%mod!=shard:continue
  G=tuple(map(int,l));h=G.count(6)
  if h>1:continue
  K,P=prepare(G)
  for m,r in enumerate(G):
   if h and r!=6:continue
   s,a,b,c,d,n=scope(G,K,P,m)
   label=''.join('5679XYZ'[x.bit_length()-1] for x in d) if isinstance(d,tuple) else '-'
   print(k,l,m,r,s,a,b,c,n,label,flush=True)
   counts[s]+=1
 print(sorted(counts.items()),file=sys.stderr,flush=True)
