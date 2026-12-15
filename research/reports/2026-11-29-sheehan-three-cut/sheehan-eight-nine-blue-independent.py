from itertools import combinations
from collections import Counter,defaultdict
def mat(L):
 if not L:yield ();return
 a,*S=L
 for b in S:
  for M in mat(tuple(x for x in S if x!=b)):yield ((a,b),)+M
def vertices(M):return {x for e in M for x in e}
def connected(A,B):
 L=vertices(A)
 if not L:return True
 seen={min(L)}
 while True:
  T=seen|{y for x,y in A+B if x in seen}|{x for x,y in A+B if y in seen}
  if T==seen:return T==L
  seen=T
L=tuple(range(8)); MM=list(mat(L));P=MM[0]
types=[]
for R in MM:
 for i in range(8):
  D=tuple(e for j,e in enumerate(R) if i>>j&1)
  E=tuple(e for e in R if e not in D)
  types.append((R,D,E,vertices(D)))
assert len(types)==840
def row(M,a,b,same):
 out=0
 for i,(R,D,E,S) in enumerate(types):
  W=tuple(e for e in M if e[0] in S)
  if any((x in S)!=(y in S) for x,y in M):continue
  if ((a in W)==(b in W))!=same:continue
  if connected(D,W) and connected(E,tuple(e for e in M if e not in W)):out|=1<<i
 return out
def literal_support(n,blue,red,ports,k):
 edge=blue+red;ret=set(); masks=defaultdict(list)
 for S in combinations(L,2*k):masks[tuple(sum(ports[i]==j for i in S) for j in range(n))].append(S)
 for F in combinations(edge,n-k):
  comps=[{i} for i in range(n)];deg=[0]*n
  for a,b in F:
   deg[a]+=1; deg[b]+=1
   A=next(C for C in comps if a in C);B=next(C for C in comps if b in C)
   if A==B or deg[a]>2 or deg[b]>2:break
   A.update(B);comps.remove(B)
  else:
   out={}
   for S in masks[tuple(2-d for d in deg)]:
    R=tuple(sorted(tuple(i for i in S if ports[i] in C) for C in comps))
    ret.add(R)
 return ret
def test(n, blue, red, ports, P):
 single=literal_support(n,blue,red,ports,1)
 double=literal_support(n,blue,red,ports,2)
 S=len(single);D=len(double)
 bans=[]
 for i,(R,A,B,V) in enumerate(types):
  if len(A)==1 and A in single or len(B)==1 and B in single: bans.append((1<<i,0))
  if len(A)==2:
   if any(X!=A and vertices(X)==vertices(A) for X in double) or any(X!=B and vertices(X)==vertices(B) for X in double):bans.append((1<<i,0))
 bad=[];stats=Counter()
 for Q in MM:
  if not connected(P,Q):continue
  cachekey=(P,Q)
  if cachekey not in bases:
   eq={(r,0) for M in MM if not set(M)&set(Q) for r in eqcache[M]}
   for i,(R,A,B,V) in enumerate(types):
    if not A and connected(P,R):eq.add((1<<i,int(R==Q)))
   base={}
   for u,v in sorted(eq):
    while u:
     j=u.bit_length()-1
     if j not in base:base[j]=(u,v);break
     a,b=base[j];u^=a;v^=b
    else:assert not v
   vlist=[]
   for i in range(840):
    x,r=1<<i,0
    for j,(u,v) in sorted(base.items(),reverse=True):
     if (x>>j)&1: x^=u;r^=v
    vlist.append((x,r))
   bases[cachekey]=vlist
  vlist=bases[cachekey];base={}
  for i,v in bans:
   u,r=vlist[i.bit_length()-1];v^=r
   while u:
    j=u.bit_length()-1
    if j not in base:base[j]=(u,v);break
    a,b=base[j];u^=a;v^=b
   else:
    if v:stats['contradiction']+=1;break
  else:bad.append(Q)
 print(n,red,ports,'single',S,'double',D,'fail',len(bad),'Q',bad[:2],flush=True)
 return bad
bases={}
if __name__=='__main__':
 eqcache={M:[row(M,a,b,same) for a,b in combinations(M,2) for same in (True,False)] for M in MM}
 cases=0
 for n in range(9,10):
  ed=lambda a,b:tuple(sorted((a,b)))
  blue=tuple(ed(i,(i+1)%n) for i in range(n))
  for red in combinations([e for e in combinations(range(n),2) if e not in blue],n-4):
   if any(tuple(sorted(ed((sgn*a+k)%n,(sgn*b+k)%n) for a,b in red))<red for sgn in (-1,1) for k in range(n)):continue
   C=[{i} for i in range(n)];deg=[0]*n
   for a,b in red:
    deg[a]+=1;deg[b]+=1
    A=next(D for D in C if a in D);B=next(D for D in C if b in D)
    if A==B or deg[a]>2 or deg[b]>2:break
    A.update(B);C.remove(B)
   else:
    ports=tuple(i for S in C for i in sorted(S) for j in range(2-deg[i]))
    assert not test(n,blue,red,ports,P)
    cases+=1
 assert cases==2273
 print(cases,'independent literal arm orbits; no compatible reference survives')

