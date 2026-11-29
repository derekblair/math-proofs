from itertools import combinations
from collections import Counter
from pathlib import Path
import json
import sys
kind=sys.argv[1] if len(sys.argv)>1 else 'Y-prism'
A,=json.loads(Path('CHARTS.json').read_text())[kind]
from functools import reduce
P=list(range(40)); ALL=127
for j in range(7):assert sum(a>>j&1 for a in A)==13
E=list(combinations(P,2));I={p:i for i,p in enumerate(E)}
cols=[[]for e in E];B=[];Q=[]
M=Counter()
for q in combinations(P,4):
 e=list(combinations(q,2))
 c=A[q[0]]&A[q[1]]
 if any(A[i]&A[j]!=c for i,j in e):continue
 if reduce(int.__or__,(A[i] for i in q))!=ALL:continue
 v=sum(1<<I[p]for p in e)
 idx=len(B);B.append(v);Q.append(q);M[c.bit_count()]+=1
 for p in e:cols[I[p]].append(idx)
nodes=leaves=0;stats=Counter()
print('initial',M,Counter(map(len,cols)),flush=True)
def counts(P, lines, C):
  dat=sorted((tuple(sorted(set(t)-C)),next(iter(set(t)&C))) for t in lines if len(set(t)&C)==1)
  Bs=[a for a,r in dat]
  labs=[]
  v=sorted(P-C);idx={p:i for i,p in enumerate(v)}
  R=[]
  for triple,r in dat:
    labs.append(r);R.append(sum(1<<idx[p]for p in triple))
  for omit in (set(a)for a in lines if set(a)<=C):
    keep=[p for p in sorted(C)if not p in omit]
    banks=[[i for i,r in enumerate(labs) if r==p]for p in keep]
    packs=[]
    def rec(allp, remaining,block):
      if not remaining:
        packs.append(block);return
      live=[[i for i in b if not R[i]&allp]for b in remaining]
      key=min(range(len(live)),key=lambda x:len(live[x]))
      for i in live[key]:
        rec(allp|R[i],remaining[:key]+remaining[key+1:],block|(1<<i))
    rec(0,banks,0)
    kept=sum(1<<i for i,p in enumerate(labs)if p in keep)
    hist=[[]for _ in Bs]
    for q in packs:
      w=q
      while w:
        z=(w&-w).bit_length()-1;w&=w-1;hist[z].append(q)
    def has(w):
      if not w:return True
      U=w;best=None
      while U:
        z=(U&-U).bit_length()-1;U&=U-1
        b=[q for q in hist[z]if q&w==q]
        if not b:return False
        if best is None or len(b)<len(best):best=b
        if len(b)==1:break
      return any(has(w^q)for q in best)
    yield (len(packs),has(kept))


def verify(sol):
  lines=[Q[i]for i in sol]
  C={i for i,a in enumerate(A)if a&1}
  for j,(count,ok) in enumerate(counts(set(P),lines,C)):
    if not ok:return ('reject',j)
  join={p:frozenset(t)for t in lines for p in combinations(t,2)}
  L=lambda a,b:join[min(a,b),max(a,b)]
  closed=set();count=Counter()
  for t in lines:
    for a in P:
      if a in t:continue
      F=frozenset().union(*(L(a,d)for d in t))
      assert len(F)==13
      if F in closed:continue
      if all(L(u,v)<=F for u,v in combinations(sorted(F),2)):
        closed.add(F)
        for t2 in lines:
          if set(t2)<=F:
            count[t2]+=1
            if count[t2]>2:return ('survive-orthogonal-but-violates-global-cap',)
  return ('survive-both',len(closed))

zero_rank={pair:i for i,pair in enumerate(combinations(tuple(i for i,label in enumerate(A)if not label),2))}
rows_zero={}
for i,q in enumerate(Q):
  z=tuple(x for x in q if not A[x])
  if len(z)!=2:continue
  rank=zero_rank[z]
  x,=(x for x in q if A[x].bit_count()==4)
  rows_zero[i]=rank,x

def solve(R,sol,normalized=()):
 global nodes,leaves
 nodes+=1
 if not R:
  leaves+=1
  v=verify(sol)
  stats[v]+=1
  if stats[v]==1:
   print('FOUND',nodes,leaves,v,flush=True)
  return
 C=None
 S=R
 while S:
  j=(S&-S).bit_length()-1;S&=S-1
  c=[i for i in cols[j]if B[i]&R==B[i]]
  if not c:return
  if C is None or len(c)<len(C):
   C=c
   if len(C)==1:break
 for i in C:
  q=rows_zero.get(i)
  if q is not None:
    if any((r<q[0]) !=(x<q[1]) for r,x in normalized):continue
  solve(R^B[i],sol+[i],(*normalized,q) if q is not None else normalized)
solve((1<<len(E))-1,[])
print('DONE',nodes,leaves,stats,flush=True)
