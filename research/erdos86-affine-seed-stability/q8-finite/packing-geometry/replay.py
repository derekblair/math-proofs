#!/usr/bin/env python3
from itertools import combinations
from collections import Counter,defaultdict
from math import comb
N=8
def configs(k):
 for coords in combinations(range(N),k):
  D=sum(1<<i for i in coords)
  for v in range(1<<N):
   if not(v&D):yield D,v
F=list(configs(4));S=list(configs(2))
def adjacent(f,g):
 D,x=f;E,y=g
 return (D&E).bit_count()==3 and (x^y)&~(D|E)==0
A=[set() for f in F]
for i,j in combinations(range(len(F)),2):
 if adjacent(F[i],F[j]):A[i].add(j);A[j].add(i)
tri=Counter()
for i,adj in enumerate(A):
 for j in adj:
  if j<=i:continue
  for k in adj&A[j]:
   if k<=j:continue
   roots=[F[t][0] for t in (i,j,k)]
   kind='star' if (roots[0]&roots[1]&roots[2]).bit_count()==3 else 'top'
   assert (roots[0]|roots[1]|roots[2]).bit_count()==(6 if kind=='star' else 5)
   C=adj&A[j]&A[k]
   assert len(C)==(2 if kind=='star' else 4)
   assert sum(v in A[u] for u,v in combinations(C,2))==(1 if kind=='star' else 4)
   tri[kind]+=1
print('faces',len(F),'adjacent pairs',sum(map(len,A))//2,'triangles',dict(tri))
def members(q,fs):
 D,x=q
 return tuple(i for i,(T,y) in enumerate(fs) if (D&T)==D and (x^y)&~T==0)
for s,Nsquare in [(3,31),(4,32),(5,35)]:
 family=[(31^(1<<i),0) for i in range(s)]
 buckets=defaultdict(list)
 for q in S:buckets[members(q,family)].append(q)
 pick=[]
 for t,L in sorted(buckets.items()):
  if len(t)==3:pick.extend(L)
  if len(t)==2:
   if s==5 and ((t[0]-t[1])%s in (1,s-1)):pick.extend(L[1:])
   else:pick.extend(L)
  if len(t)==1 and s<=4:pick.extend(L[:5 if s==3 else 1])
 assert len(set(pick))==len(pick)==Nsquare
 assert all(sum(i in members(q,family) for q in pick)==16 for i in range(s))
 print('sharp fixture:',Nsquare,'squares,',s,'faces each containing 16')
