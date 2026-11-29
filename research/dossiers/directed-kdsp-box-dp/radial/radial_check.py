"""Exact small comparison of radial decision to exhaustive directed 3-DSP."""
from itertools import product
from collections import Counter
import random,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'affine-barrier'))
from all_three_support import dijkstra,realize

def data(G,S,T):
 k=len(S);n=len(G);rev=[[] for _ in G]
 for u,L in enumerate(G):
  for v,w in L:rev[v].append((u,w))
 f=[dijkstra(G,s) for s in S];b=[dijkstra(rev,t) for t in T]
 if any(t not in F for t,F in zip(T,f)):return None
 l=[F[t] for t,F in zip(T,f)]
 pi=[[min(f[i].get(v,l[i]),l[i]) for i in range(k)] for v in range(n)]
 E=[{(u,v) for u,L in enumerate(G) for v,w in L
     if u in F and v in B and F[u]+w+B[v]==l[i] and
     (u==S[i] or u not in S+T) and (v==T[i] or v not in S+T)}
    for i,(F,B) in enumerate(zip(f,b))]
 return pi,E

def find_center(pi,E):
 k=len(E)
 verts=[{u for e in L for u in e} for L in E]
 def ok(p):
  for i,V in enumerate(verts):
   for v in V:
    A=[a-b for a,b in zip(pi[v],p)]
    if A[i] not in (min(A),max(A)):return False
  return True
 if ok([0]*k):return [0]*k
 opt=[[(k,0)]+[(j,w) for j in range(k) if j!=i for w in sorted({x[i]-x[j] for x in pi})]
      for i in range(k)]
 for Q in product(*opt):
  p={k:0}
  def get(i,live):
   if i in p:return p[i]
   if i in live:return None
   j,w=Q[i]
   z=get(j,live|{i})
   if z is not None:p[i]=z+w;return p[i]
  P=[get(i,set()) for i in range(k)]
  if None not in P and ok(P):return P
 return None

def exhaustive(E,S,T):
 def paths(h,P):
  u=P[-1]
  if u==T[h]:yield set(P);return
  for v,w in E[h]:
   if v==u:yield from paths(h,P+[w])
 return any(sum(map(len,R))==len(set.union(*R)) for R in product(*(list(paths(i,[s])) for i,s in enumerate(S))))

def radial(pi,E,S,T,p):
 k=len(E);n=len(pi);rad=[];tie=[];out=[set() for _ in E]
 for v,Q in enumerate(pi):
  d=[x-y for x,y in zip(Q,p)]
  rad.append(max(d)-min(d));tie.append((sum(max(d)-x for x in d),Q[0]))
  for i,x in enumerate(d):
   if x==max(d):out[i].add(v)
 opts=[]
 for h,L in enumerate(E):
  for u,v in L:
   assert not(u in out[h] and v not in out[h])
   if (u in out[h])==(v in out[h]):
    if u in out[h]:assert rad[u]<=rad[v]
    else:assert rad[v]<=rad[u]
    if rad[u]==rad[v]:assert tie[u]<tie[v]
  if S[h] in out[h] or T[h] not in out[h]:opts.append([[(h,S[h],T[h],S[h] in out[h])]])
  else:opts.append([[(h,S[h],u,False),(h,v,T[h],True)] for u,v in L if u not in out[h] and v in out[h]])
 radii=sorted(set(rad))
 for frags in product(*opts):
  A=sum(frags,[]);steps=[]
  for i,u,v,inc in A:
   es=[set() for _ in pi]
   for a,b in E[i]:
    if (a in out[i])!=inc or (b in out[i])!=inc:continue
    if inc:es[a].add(b)
    else:es[b].add(a)
   steps.append((u if inc else v,v if inc else u,es))
  states={tuple(s for s,t,_ in steps)}
  for r in radii:
   nex=set()
   for P in states:
    def step(j,V,ans):
     if j==len(steps):nex.add(tuple(ans));return
     u=P[j];_,t,L=steps[j]
     if u<0 or rad[u]>r:step(j+1,V,ans+[u]);return
     assert rad[u]==r
     def local(x,W):
      if x in W or x in V:return
      W=W|{x}
      if x==t:step(j+1,V|W,ans+[-1]);return
      for y in L[x]:
       if rad[y]>r:step(j+1,V|W,ans+[y])
       else:local(y,W)
     local(u,set())
    step(0,set(),[])
   states=nex
  if tuple([-1]*len(steps)) in states:return True
 return False

def is_cyclic(E,n):
 U=set.union(*E)
 V=set(range(n))
 while V:
  r={v for v in V if not any(u in V and w==v for u,w in U)}
  if not r:return True
  V-=r
 return False

def main():
 rng=random.Random(281);C=Counter()
 for ix in range(800):
  n=7+ix%3;S=[0,1,2];T=[3,4,5]
  G=[[(v,rng.randrange(1,4)) for v in range(n) if u!=v and rng.random()<.30] for u in range(n)]
  D=data(G,S,T)
  if not D:continue
  pi,E=D
  c=find_center(pi,E)
  if c is None:C['reject promise']+=1;continue
  expected=exhaustive(E,S,T)
  out=radial(pi,E,S,T,c)
  assert out==expected,(G,S,T,pi,E,c,out,expected)
  C['agree']+=1
  if c!=[0]*3:C['nonzero forest']+=1
  if is_cyclic(E,n):
   C['cycle yes' if out else 'cycle no']+=1
  if out:C['yes']+=1
  else:C['no']+=1
 for yes in (False,True):
  S=[0,1,2];T=[3,4,5]
  G=[[(6,2)],[(7,2)],[(5,5),(6,2),(7,2)],[],[],[],[(7,1),(4,2)],[(6,1),(3,2)]]
  if yes:G[0].append((8,2));G.append([(3,3)])
  pi,E=data(G,S,T);p=find_center(pi,E)
  assert p is not None and is_cyclic(E,len(G))
  assert radial(pi,E,S,T,p)==exhaustive(E,S,T)==yes
  C['constructed cycle yes' if yes else 'constructed cycle no']+=1
 _,_,G,_,s,t,*_=realize(5)
 pi,E=data(G,[s(i) for i in range(3)],[t(i) for i in range(3)])
 assert find_center(pi,E) is None
 print(dict(C),flush=True)
 print('all-three support obstruction correctly rejects center promise',flush=True)
if __name__=='__main__':main()
