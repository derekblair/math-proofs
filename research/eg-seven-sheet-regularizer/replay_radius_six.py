from pathlib import Path
from itertools import combinations,combinations_with_replacement
from collections import defaultdict,Counter
from functools import lru_cache
import argparse,gzip,json,sys
from shape_replay import graph,validate

def load(path):
 with (gzip.open(path,"rt") if str(path).endswith(".gz") else Path(path).open()) as f:return [json.loads(l)for l in f if l.endswith('\n')]

def eliminate(masks,budget):
 @lru_cache(None)
 def cover(wait,r):
  if not wait:return True
  if not r:return False
  z=wait[0]
  while z:
   t=z&-z;z-=t
   if cover(tuple(w for w in wait if not w&t),r-1):return True
  return False
 return not cover(tuple(sorted(set(masks),key=int.bit_count)),budget)

@lru_cache(None)
def fixed(w,g):
 return graph(list(w),list(g),())

def test_bundle(B,w,g,r):
 assert len(B)>0
 F=fixed(tuple(w),tuple(g))
 all_terms=set();families=[]
 for k,terms,C in B:
  S=tuple(tuple(x)for x in terms)
  assert len({u for a,b,_ in S for u in (a,b)})==2*len(S)
  assert all(4<=a<b<34 and 0<=q<7 for a,b,q in S)
  edges={(min(x,y),max(x,y)):term for term in S
         for a,b,q in [term] for i in range(7)
         for x,y in [(7*a+i,7*b+(i+q)%7)]}
  assert len(edges)==7*len(S) and not any(e in F for e in edges)
  assert k in [4,8,16,32] and len(C)==len(set(C))==k
  assert all(0<=u<238 for u in C)
  K={tuple(sorted((a,b))) for a,b in zip(C,C[1:]+C[:1])}
  assert all(e in F or e in edges for e in K)
  changed=K&edges.keys()
  assert {edges[e]for e in changed}==set(S)
  all_terms.update(S)
  families.extend({tuple(sorted((7*(a//7)+(a+i)%7,7*(b//7)+(b+i)%7)))
                for a,b in changed} for i in range(7))
 p=Counter(e for seq in families for e in seq)
 if sum(v for _,v in p.most_common(r))>=len(families):
  i={t:l for l,t in enumerate(sorted(p))}
  masks=[sum(1<<i[t]for t in s)for s in families]
  assert eliminate(masks,r)
 return tuple(sorted(all_terms))

def replay(a):
 g,w=[1,1,a.gain],[1,1,2,2,1,29]
 strict1=load(a.strict_unary)
 soft1=load(a.soft_unary)
 strict=load(a.strict_certificates)
 soft=load(a.soft_certificates)
 # Verify literal cycles in bundles and proof of their robustness.
 X={test_bundle([row],w,g,4)[0] for row in strict1}
 T={test_bundle([row],w,g,3)[0] for row in soft1}
 print('primitive unary witnesses',len(X),len(T),flush=True)
 JJ=[test_bundle(B,w,g,6)for B in strict]
 K=[test_bundle([row],w,g,3)for row in soft]
 print('higher witnesses validated',len(JJ),len(K),flush=True)
 E=graph(w,g,())
 pool=[(u,v,q)for u,v in combinations(range(4,34),2)for q in range(7)
       if (7*u,7*v+q) not in E and (u,v,q)not in X]
 idx={e:i for i,e in enumerate(pool)}
 inc=[0]*34
 for i,(u,v,g) in enumerate(pool):inc[u]|=1<<i;inc[v]|=1<<i
 bad=[inc[u]|inc[v]for u,v,_ in pool]
 weak=[0]*len(pool)
 for fname,F in ((a.strict_binary,bad),(a.soft_binary,weak)):
  for l in Path(fname).open():
   u,v,q,x,y,s,k=map(int,l.split())
   assert len({u,v,x,y})==4 and k in [4,8,16,32]
   p,j=idx.get((u,v,q)),idx.get((x,y,s))
   if None not in (p,j):F[p]|=1<<j;F[j]|=1<<p
 print('binary indexes built',flush=True)
 soft1mask=sum(1<<idx[t] for t in T if t in idx)
 strictMention=[[]for _ in pool];weakMention=[[]for _ in pool]
 A=(1<<len(pool))-1
 usedS=set();usedW=set()
 for j,S in enumerate(JJ):
  if not all(e in idx for e in S):continue
  codes=[idx[e]for e in S]
  if len(S)==1:A&=~(1<<codes[0]);usedS.add(j)
  elif len(S)==2:
   x,y=codes;bad[x]|=1<<y;bad[y]|=1<<x;usedS.add(j)
  else:
   mask=sum(1<<i for i in codes)
   for i in codes:strictMention[i].append((mask,j))
 for j,S in enumerate(K):
  if all(e in idx for e in S):
   codes=[idx[e]for e in S];mask=sum(1<<i for i in codes)
   for i in codes:weakMention[i].append((mask,j))
 calls=0
 def extend(previous, additions):
  q=list(previous)
  for t in additions:
   if any((u&t)==u for u in q):continue
   q=[u for u in q if (u&t)!=t];q.append(t)
  return tuple(q)
 @lru_cache(maxsize=32768)
 def possible(req):
  universe=0
  common=(1<<len(pool))-1
  for t in req:common&=t;universe|=t
  if common:return True
  m=min(req,key=int.bit_count)
  if m.bit_count()<2:return False
  bits=[];Q=m
  while Q:
   bit=Q&-Q;Q-=bit;bits.append(bit)
  phantom=1<<len(pool)
  for seq in combinations_with_replacement(bits,4):
   C=Counter(seq)
   if max(C.values())>2:continue
   preserve=(universe|phantom)&~sum(t for t,v in C.items()if v==2)
   obligations=[]
   for t in req:
    k=sum(bool(x&t)for x in seq)
    if k<2:break
    if k==2:preserve&=t
    if k==3:obligations.append(t)
    if not preserve:break
   else:
    P=preserve
    while P:
     x=P&-P;P-=x
     Q=preserve&~x if x in C else preserve
     for t in obligations:
      if not x&t:Q&=t
     if Q:return True
  return False
 def go(free,avail,picked,requirements):
  nonlocal calls
  calls+=1
  if not free:return True
  p=min(sorted(free),key=lambda v:(inc[v]&avail).bit_count())
  B=inc[p]&avail
  while B:
   b=B&-B;B-=b;i=b.bit_length()-1;now=picked|b
   V=avail&~bad[i]
   for F,j in strictMention[i]:
    missing=F&~now
    if not missing:usedS.add(j);break
    if missing&V==missing and missing&(missing-1)==0:V&=~missing;usedS.add(j)
   else:
    add=[b] if soft1mask&b else []
    W=weak[i]&picked
    while W:
     bit=W&-W;W-=bit;add.append(bit|b)
    req=extend(requirements,add)
    if not possible(req):continue
    for F,j in weakMention[i]:
     if F&now==F:
      req=extend(req,[F]);usedW.add(j)
      if not possible(req):break
    else:
     u,v,g=pool[i]
     if go(free-{u,v},V,now,req):return True
  return False
 try:
  assert not go(set(range(4,34)),A,0,())
 except AssertionError:
  print('verification finite problem still SAT',calls,flush=True);raise
 print('independent radius6 exhaustion',a.gain,calls,'replayed',len(strict),len(soft),'retains',len(usedS),len(usedW),flush=True)

if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('gain',type=int,choices=(3,5))
 p.add_argument('strict_unary')
 p.add_argument('strict_binary')
 p.add_argument('soft_unary')
 p.add_argument('soft_binary')
 p.add_argument('strict_certificates')
 p.add_argument('soft_certificates')
 replay(p.parse_args())
