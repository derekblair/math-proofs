from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
from collections import Counter,defaultdict
def H(v):
 v=list(v);m=len(v);d=1
 while d<m:
  for j in range(m):
   if not j&d:
    a,b=v[j],v[j|d];v[j],v[j|d]=a+b,a-b
  d*=2
 return v
P=(6,-2,-10,-18)
@lru_cache(None)
def moment(tp,k):
  target=128*k
  J=[(n,{(t*t,s*t) for t in range(-k,k+1,2)for s in (-1,1)if s*t%8==m and s*(a-3*t) in P}) for n,a,m in tp]
  if any(not j for n,j in J):return ()
  W={(0,0)}
  for n,C in J:
   for i in range(n):
    W={(x+e,s+v)for x,s in W for e,v in C if x+e<=target}
    if not W:return ()
  return tuple(sorted(s//16 for e,s in W if e==target and s%32==0 and 2<=s//16<=k))
S=set();T=defaultdict(set);OUT=defaultdict(set); BUD=set(); TARGET=set()
for r in (4,5):
 B=(0,*(1<<i for i in range(r)))
 for X in combinations(sorted(set(range(1<<r))-set(B)),7-len(B)):
  for signs in product((1,-1),repeat=len(X)):
   v=[0]*(1<<r)
   for x in B:v[x]=1
   for x,s in zip(X,signs):v[x]=s
   a=[(((-1)**r*z+1)%3)-1 for z in H(v)]
   u=(128>>r)*sum(bool(x) for x in a)
   A=tuple((128>>r)*x for x in H(a))
   if (r,A) in S:continue
   S.add((r,A))
   assert all(x%4==0 for x in A)
   hist=Counter((abs(x),2 if x%8==4 else 6) for x in A)
   hist[0,6]+=128-len(A)
   tp=tuple((n,a,m) for (a,m),n in sorted(hist.items(),reverse=True) if n)
   for k in range(2,24,2):
    R=moment(tp,k)
    if all(x%8==0 for x in A):R=tuple(b for b in R if 4<=b<=2*k-24)
    if R:
     for b in R:T[r,u,k].add(b)
     OUT[r,u].add(A)
     for b in R:
      opt=[("inside",max((128>>r)*sum(not a[x] and ((x&z).bit_count()&1)==h for x in range(1<<r)) for z in range(1,1<<r) for h in (0,1))),
           ("transverse",(128-u)//2)]
      for typ,maxz in opt:
       if b==2 and typ=="inside":continue
       pp=2 if b==2 else 0
       upper=maxz-k+b
       for w in (20,23):
        if k+pp<=w and 3*upper>=6*k-2*(36+4*w-u)+12*pp:
         BUD.add((w,r,u,k,b,typ))
         for p in range(pp,w-k+1):
          if 3*upper>=6*k-2*(36+4*w-u)+12*p:
           TARGET.add((w,r,u,k,p))
for (r,u,k),B in sorted(T.items()):print(r,u,k,sorted(B),flush=True)
assert not any(u==104 for w,r,u,k,b,z in BUD)
assert not any(u==92 and b==2 for w,r,u,k,b,z in BUD)
for w in (20,23):
 for key in sorted({(r,u) for ww,r,u,*_ in BUD if ww==w}):
  r,u=key;print('budget',w,r,u,sorted({k for ww,rr,uu,k,*_ in BUD if (ww,rr,uu)==(w,r,u)}),flush=True)
print('terminal allowed numeric/radical rows',len(BUD),flush=True)
Path('w136-m23-min7-phase-budget-2136.rows').write_text(repr(sorted(BUD)))
Path('w136-m23-min7-phase-budget-pre-2136.rows').write_text(repr(sorted((r,u,k,b) for (r,u,k),B in T.items() for b in B)))

if Path("w136-m23-min-seven-2045.ids").exists():
 IDs=__import__("ast").literal_eval(Path("w136-m23-min-seven-2045.ids").read_text())
 with open("w136-m23-min7-phase-budget-2136.targets","w") as f:
  for ko,uo,r,uu,p,i,w,k in IDs:
   u=uu<<(7-r)
   if r==6 or (w,r,u,k,p) in TARGET:f.write(" ".join(map(str,(ko,uo,r,uu,p,i)))+"\n")
 print("targets",len(IDs),"retain",sum(r==6 or (w,r,uu<<(7-r),k,p) in TARGET for ko,uo,r,uu,p,i,w,k in IDs))
