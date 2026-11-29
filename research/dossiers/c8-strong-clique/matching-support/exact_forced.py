"""Exact packing relaxation for unresolved support/type cliques."""
import json,sys
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from collections import Counter

def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z

def dedup(xs):return list(dict.fromkeys(xs))

def solve_case(g,lam,delta,ones,target=None):
 n=len(g);cap=tuple(delta-x.bit_count() for x in g)
 if target is None:
  target=7*delta-20
 old=[(i,j) for i,j in combinations(range(n),2) if (g[i]>>j)&1 and
      all(((g[i]|g[j]|(1<<i)|(1<<j))&(3<<q)) for q in range(0,n,2))]
 Z=len(old);conf=[0]*Z
 for x,y in combinations(range(Z),2):
  i,j=old[x];a,b=old[y]
  if len({i,j,a,b})==4 and not((g[i]|g[j])&((1<<a)|(1<<b))):conf[x]|=1<<y;conf[y]|=1<<x
 @lru_cache(None)
 def inside(E):
  if not E:return 0
  i=max(bits(E),key=lambda i:(conf[i]&E).bit_count())
  if not conf[i]&E:return E.bit_count()
  return max(1+inside(E&~(conf[i]|(1<<i))),inside(E^(1<<i)))
 @lru_cache(None)
 def edge_possible(A,B):
  if A.bit_count()>=delta or B.bit_count()>=delta:return False
  mat=[v|(((A>>i)&1)<<n)|(((B>>i)&1)<<(n+1)) for i,v in enumerate(g)]+[A,B]
  def rec(v,left,free):
   if left==1:return bool(mat[v]>>(n+1)&1)
   return any(rec(y,left-1,free^(1<<y)) for y in bits(mat[v]&free))
  return not rec(n,7,(1<<n)-1)
 variants=[]
 for i,(A,H) in enumerate(lam):
  if any(cap[x]<=0 for x in bits(A)):continue
  for T in range(1,H+1):
   if T&~H:continue
   E=0
   for q,(a,b) in enumerate(old):
    qmask=(1<<a)|(1<<b)
    if all((A|g[u]|(1<<u))&qmask for u in bits(T)):E|=1<<q
   variants.append((A,T,E,i))
 variants.sort(key=lambda x:(-x[1].bit_count(),x[0].bit_count(),x[0],x[1]))
 U=len(variants);compat=[0]*U
 def pair_ok(a,b):
  A,T,_,i=a;B,P,_,j=b
  if i==j and ones>>i&1:return False
  if any((P>>(x^1))&1 for x in bits(T)):return False # 3-edge augmentation
  needs=any(y!=x and not((g[x]>>y&1) or (B>>x&1) or (A>>y&1)) for x in bits(T) for y in bits(P))
  return not needs or edge_possible(A,B)
 for a in range(U):
  for b in range(a,U):
   if pair_ok(variants[a],variants[b]):compat[a]|=1<<b;compat[b]|=1<<a
 @lru_cache(None)
 def suffix_union(R):
  if not R:return 0
  q=R&-R
  return variants[q.bit_length()-1][1]|suffix_union(R^q)
 def no_forced_cycle(chosen):
  T=[variants[i] for i,q in chosen for _ in range(q)]
  mat=list(g)+[v[0] for v in T]
  for i,(A,B,_,__) in enumerate(T):
   for x in bits(A):mat[x]|=1<<(n+i)
   for j,(C,D,_,__) in enumerate(T[:i]):
    needs=any(x!=y and not((g[x]>>y&1) or (C>>x&1) or (A>>y&1))
              for x in bits(B) for y in bits(D))
    if needs:mat[n+i]|=1<<(n+j);mat[n+j]|=1<<(n+i)
  if any(x.bit_count()>delta for x in mat):return False
  for root in range(len(mat)-7):
   def path(x,L,d):
    if d==7:return bool(mat[x]>>root&1)
    return any(path(y,L^(1<<y),d+1) for y in bits(mat[x]&L))
   if path(root,((1<<len(mat))-1)^((1<<(root+1))-1),0):return False
  return True
 calls=0
 @lru_cache(None)
 def search(R,remaining,E,need,chosen):
  nonlocal calls
  calls+=1
  have=inside(E)
  if have>=need:return () if no_forced_cycle(chosen) else None
  if not R or have+sum(remaining[i] for i in bits(suffix_union(R)))<need:return None
  idx=(R&-R).bit_length()-1; B=R^(1<<idx);A,T,Ef,_=variants[idx]
  d=min(remaining[i] for i in bits(A)); w=T.bit_count()
  if not(compat[idx]>>idx&1):d=min(d,1)
  for q in range(d,0,-1):
   new=tuple(v-q*int((A>>i)&1) for i,v in enumerate(remaining))
   G=B&compat[idx]
   for j in list(bits(G)):
    if any(new[i]==0 for i in bits(variants[j][0])):G^=1<<j
   sol=search(G,new,E&Ef,need-q*w,chosen+((idx,q),))
   if sol is not None:return ((idx,q),)+sol
  return search(B,remaining,E,need,chosen)
 found=search((1<<U)-1,cap,(1<<Z)-1,target,())
 return found,calls,U

if __name__ == '__main__':
 for k in map(int,sys.argv[1:]):
  rows=Path(f'c8supportInside{k}.data').read_text().splitlines()
  inp=json.loads(Path(f'c8supportTypes{k}.rem').read_text());bad=[];count=Counter()
  maxD=10 if k==4 else 17
  for jj,(i,S,one,_,z,lo) in enumerate(inp):
   t,r=rows[i].split(';');_,_,*g=t.split();g=list(map(int,g));T=[tuple(map(int,u.split(':'))) for u in r.split()]
   indices=list(bits(S));active=[T[a] for a in indices];ones=sum(1<<a for a,b in enumerate(indices) if one>>b&1)
   for delta in range(lo,maxD+1):
    res,calls,U=solve_case(g,active,delta,ones)
    count['tests']+=1;count['calls']+=calls
    if res is not None:bad.append((i,S,delta,res));print('SURV',k,bad[-1],flush=True)
   if jj and jj%20==0:print(k,'progress',jj,len(inp),len(bad),flush=True)
  print(k,'DONE',dict(count),'bad',len(bad),flush=True)
  Path(f'c8supportExact{k}.rem').write_text(json.dumps(bad)+'\n')
 
