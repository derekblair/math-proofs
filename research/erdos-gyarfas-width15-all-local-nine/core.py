from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
from functools import lru_cache
words={tuple(map(int,w)):int(m) for w,a,b,c,m in map(str.split,Path('REPLAY.log').read_text().splitlines()) if int(m)}
sizes=(5,6,7,9)
V=[]
for s,a,b,c in product(range(2),sizes,sizes,sizes):
 if a==5: continue
 l=(a,b) if s==0 else (b,a)
 r=(a,c) if s==0 else (c,a)
 V.append((l,r,s))
flip={v:(v[0][::-1],v[1][::-1],1-v[2]) for v in V}
nxt={v:[w for w in V if v[1]==w[0]] for v in V}
T=defaultdict(list)
for a in V:
 for b in nxt[a]:
  for c in nxt[b]:
   l,r,s=b
   w=(l[s],l[1-s],r[1-s],a[0][1-a[2]],c[1][1-c[2]])
   m=(a[2]==s)+2*(c[2]==s)
   if words.get(w,0)>>m&1:
    T[a,b].append((b,c))
 
def canonical(A):
 def ext(B):
  C=B+[(l[::-1],r[::-1],1-s) for l,r,s in B]
  return [tuple(C[i:i+15]) for i in range(30) if i+15<=len(C)] + [tuple((C+C)[i:i+15]) for i in range(16,30)]
 B=[(r,l,s) for l,r,s in A[::-1]]
 return min(ext(A)+ext(B))
sched={}
for v in T:
 w=tuple(map(flip.get,v))
 @lru_cache(None)
 def avail(x,k):
  if k==0:return x==w
  return any(avail(y,k-1) for y in T.get(x,()))
 def recover(x,k,acc):
  if k==0:
   assert x==w
   A=canonical(acc);sched[A]=sum(r.count(9) for l,r,s in A);return
  for y in T.get(x,()):
   if avail(y,k-1):recover(y,k-1,acc+[x[0]])
 if avail(v,15):recover(v,15,[])
def boundary(A):
 B=list(A)+[(l[::-1],r[::-1],1-s) for l,r,s in A]
 S=[i for i,(_,_,s) in enumerate(B) if s==1]
 return [(i,((S[(j+1)%len(S)]-i-1)%30)+1,B[i][1][0]) for j,i in enumerate(S)]
def cand(A):
 B=boundary(A); Ans=[]
 for i,(start,_,_) in enumerate(B):
  f,r=0,0
  for j in range(len(B)):
   _,x,y=B[(i+j)%len(B)]
   f+=y-2;r+=x
   if f in (6,14,30) and r<=14:
    Ans.append((f,j+1,r,start,tuple(B[(i+h)%len(B)][2] for h in range(j+1))))
   if f>=30:break
 return Ans
