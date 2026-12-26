from collections import Counter
from itertools import combinations
from pathlib import Path
from ast import literal_eval
import sys
from skeleton_census import run
from support_census import rows

physical_edges=set(combinations(range(12),2))
B=tuple(combinations(range(6),2));edge={p:1<<j for j,p in enumerate(B)}
tog=lambda M: tuple(sorted(tuple(sorted((u^1,v^1))) for u,v in M))
def project(M, fixed):
 mask=0; loops=0; count=Counter()
 for u,v in M:
  a,b=u//2,v//2
  if a==b:
   assert fixed;loops|=1<<a
  else:
   count[a,b]+=1
   mask|=edge[a,b]
 if fixed:
  assert all(x==2 for x in count.values())
  assert loops.bit_count()+2*len(count)==6
  return loops|(mask<<6)
 assert len(count)==6 and all(x==1 for x in count.values())
 assert Counter(v for e in count for v in e)==Counter({v:2 for v in range(6)})
 return mask

def parts(mask):
 adj={i:set() for i in range(6)}
 for (i,j),bit in edge.items():
  if mask&bit:adj[i].add(j);adj[j].add(i)
 assert all(len(a)==2 for a in adj.values())
 un=set(adj); out=[]
 while un:
  w={min(un)}
  while (new:=set.union(*(adj[v] for v in w))-w):w|=new
  un-=w;out.append(len(w))
 return tuple(sorted(out))
def cut(mask):
 return sum(bit for (a,b),bit in edge.items() if ((mask>>a)^(mask>>b))&1)
cuts={cut(x) for x in range(64)};assert len(cuts)==32
families={}
for i,(t,_,val) in enumerate(rows):
 if val[0]=='viable':
  raw,S=run(t)
  families[i]=t,tuple(s for s,h in S)
prim={};kerns=Counter()
for row in Path(sys.argv[2]).read_text().splitlines():
 if row.startswith('skeleton '):
  q=row.split(' ',5);i,k,h,n=map(int,q[1:5]);hist=literal_eval(q[5])
  assert hist.get(1,0)==n;prim[i,k]=n
assert set(prim)=={(i,k) for i,(t,S) in families.items() for k in range(len(S))}
for i,(t,S) in families.items():
 repeat=[m for m,n in Counter(t).items() if n==2]
 assert all(parts(m)==(6,) for m in repeat)
 for s in S:
  dup=[w>>6 for w,n in Counter(s).items() if n==2]
  assert len(dup)<=1 
  d=repeat+dup
  assert all(not a&b for a,b in combinations(d,2))
  D={0}
  for m in d:D|={x^m for x in D}
  assert len(D)==1<<len(d) and D&cuts=={0}
  kerns[len(repeat),len(dup)]+=1
stats=Counter();litcount=Counter();last=None;seen=set();lastF=None
for row in Path(sys.argv[1]).read_text().splitlines():
 i,k,*w=map(int,row.split())
 assert len(w)==132
 F=tuple(tuple(zip(w[j:j+12:2],w[j+1:j+12:2])) for j in range(0,132,12))
 assert F==tuple(sorted(set(F))) and len(F)==11
 assert set(e for M in F for e in M)==physical_edges
 assert all(M==tuple(sorted(M)) and sorted(v for e in M for v in e)==list(range(12)) for M in F)
 if last!=(i,k):
  assert last is None or last<(i,k)
  last=(i,k);seen=set()
 assert F not in seen;seen.add(F)
 fixed=[];pairs=[]
 for M in F:
  N=tog(M);assert N in F
  if M==N:fixed.append(project(M,True))
  elif M<N:
   m=project(M,False);assert m==project(N,False)
   pairs.append(m)
 assert len(pairs)==4 and len(fixed)==3
 t,S=families[i]; assert tuple(sorted(pairs))==t and tuple(sorted(fixed))==S[k]
 stats[len([x for x,n in Counter(pairs).items() if n==2])]+=1
 litcount[i,k]+=1
assert len(families)==93 and len(prim)==661
assert all(prim[s]==litcount[s] for s in prim)
assert sum(litcount.values())==28621
print('support families',len(families),'normalized skeletons',len(prim),'indexed free literal rows',sum(litcount.values()))
print('skeletons by repeated moved PM count and duplicated fixed PM count',sorted(kerns.items()))
print('literal rows by repeated moved-support count',sorted(stats.items()))
print('Every projected repeat-span/cut intersection is trivial; all literal edge, colour and common-flip checks pass.')
