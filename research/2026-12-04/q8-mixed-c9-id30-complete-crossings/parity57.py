from math import comb,factorial
from itertools import combinations
from functools import lru_cache
from collections import Counter
import contextlib,io,runpy
with contextlib.redirect_stdout(io.StringIO()):G=runpy.run_path('sizing.py')
bits,odds,even_shift,parity,nb=(G[k] for k in ['bits','odds','even_shift','parity','neighbors'])
from rooted import cube,edge,pm
Pcap={1:7,3:6,5:4,7:2}
@lru_cache(None)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def pair_count(a,b,c,p,q):
 return sum(C(c,j)*C(a-c,p-j)*C(b-j,q) for j in range(min(c,p)+1))
def mark(i):
 a,b,c,z,k,m,*tail=map(int,list(open('markers.in'))[i].split());P=sorted(set(tail[:m])^set(tail[m+1:]))
 if len(P)!=4:return None
 d=a^b^c^z;t=tuple(((d>>j)^(d>>k))&1 for j in range(8) if j!=k)
 A=sum(1<<j for j in P)
 Bs=sorted({w^A for w in (odds if tail[m]%2 else even_shift(P)) if (w&A)==A and ((w^A)&parity[0]).bit_count() in (5,7)})
 return t,Bs
def placements(B,r,n=7,allowed=None):
 Q,N=cube(n,allowed);p=(B&Q[0]).bit_count();assert p in (5,7)
 q=int(p==7);S=B&Q[q];L=B^S
 # Outsider needs at least one boundary neighbor, since at most one other
 # outside site can be on opposite parity. Inside roots must also be active.
 def cand(Q0,S0,L0,d):
  U=S0 if d%2 else Q0^S0
  return tuple(u for u in bits(U) if (N[u]&L0).bit_count()>=(max(0,d-2)))
 # At most one opposite exceptional site for each small-side root, and
 # at most two for large-side root. Both use conservative preliminary pools.
 Y={a:cand(Q[q],S,L,a) for a in (2,3,4,5)}
 Z={a:cand(Q[1-q],L,S,a) for a in (2,3)}
 for A in ((4,),(5,),(2,2),(3,2),(3,3)):
  for b in (2,3):
   ds=tuple(sorted(A+(b,),reverse=True))
   if ds==(2,2,2) or sum(x*(x-1)//2 for x in ds)+Pcap[r]<11:continue
   if len(A)==1:small=((v,) for v in Y[A[0]])
   elif A[0]==A[1]:small=combinations(Y[A[0]],2)
   else:small=((v,w) for v in Y[A[0]] for w in Y[A[1]] if v!=w)
   for allsmall in small:
    K=sum(1<<u for u in allsmall)
    for v in Z[b]:
     if not b%2 and not any(N[v]>>u&1 for u in bits(S)):continue
     H=K|(1<<v);masks=[N[u]&B&~H for u in (*allsmall,v)]
     avail=[a for a,u in enumerate(allsmall) if N[u]>>v&1]
     for k in range(1<<len(avail)):
      J={a for j,a in enumerate(avail) if k>>j&1}
      need=[a-int(j in J) for j,a in enumerate(A)]+[b-len(J)]
      assert min(need)>=0
      fac=C(masks[-1].bit_count(),need[-1])
      if not fac:continue
      if len(A)==1:
       N0=C(masks[0].bit_count(),need[0])
      else:
       N0=pair_count(masks[0].bit_count(),masks[1].bit_count(),(masks[0]&masks[1]).bit_count(),need[0],need[1])
      if not N0:continue
      m=9-sum(ds)+len(J)
      assert 0<=m<=4 and (m<4 or (ds,len(J)) in [((4,2),1),((3,2,2),2)])
      yield ds,(*allsmall,v),masks,need,tuple(edge(allsmall[a],v) for a in sorted(J)),m,N0*fac

def expand(t,B,n,allowed=None):
 ds,roots,L,need,J,m,z=t
 q=N=0
 def go(i,V,E):
  if i==len(roots):
   left=B&~(V|sum(1<<u for u in roots));P,_=cube(n,allowed)
   A,Q=(left&k for k in P);assert A.bit_count()==Q.bit_count()==m
   yield J+E,A,Q
   return
  for V0 in combinations(bits(L[i]&~V),need[i]):
   yield from go(i+1,V|sum(1<<v for v in V0),E+tuple(edge(roots[i],v) for v in V0))
 yield from go(0,0,())

if __name__=='__main__':
 out=Counter();sign=Counter();L=Counter()
 for i in range(92):
  ms=mark(i)
  if ms is None:continue
  t,Bs=ms;r=sum(t);S=Counter();C0=Counter();h=Counter();bpos=0;rp=0
  for B in Bs:
   yes=False
   for d,V,ls,need,H,m,z in placements(B,r):
    yes=True;rp+=1
    S[d]+=z;h[d,len(H)]+=z;C0[d]+=z*factorial(m)
   bpos+=yes
  print(i,r,len(Bs),bpos,rp,sum(S.values()),sum(C0.values()),sorted(S.items()),sorted(C0.items()),sorted(h.items()))
  out['markers']+=1;out['B']+=len(Bs);out['positive markers']+=bool(bpos);out['root joining placements']+=rp;out['stems']+=sum(S.values());out['raw']+=sum(C0.values());sign.update(S);L.update(C0)
 assert out['B']==558
 print('TOTAL',dict(sorted(out.items())))
 print('stems',sorted(sign.items()),'raw',sorted(L.items()))
