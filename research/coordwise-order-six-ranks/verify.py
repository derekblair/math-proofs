#!/usr/bin/env python3
"""Exact upper and lower rank certificates for order-six Latin squares."""
from itertools import combinations, permutations, product
import heapq
import numpy as np


def reduced_squares(n):
    first = tuple(range(n))
    rows = tuple(tuple(p for p in permutations(first) if p[0] == i)
                 for i in first)
    def extend(prefix, masks):
        if len(prefix) == n:
            yield prefix
            return
        for row in rows[len(prefix)]:
            bits = tuple(1 << x for x in row)
            if all(not (m & b) for m, b in zip(masks, bits)):
                yield from extend(prefix + (row,), tuple(m | b for m, b in zip(masks, bits)))
    return set(extend((first,), tuple(1 << i for i in first)))


def reduced_orbit(table):
    n = len(table)
    ret = set()
    for first in table:
        for cols in permutations(range(n)):
            relabel = {first[b]: a for a, b in enumerate(cols)}
            ret.add(tuple(sorted(tuple(relabel[row[b]] for b in cols) for row in table)))
    return ret



N=6
S=reduced_squares(N)
MP={}
R=[]
sizes=[]
while S:
    t=min(S); O=reduced_orbit(t); k=len(R); R.append(t); sizes.append(len(O))
    assert O <= S
    for u in O: MP[u]=k
    S-=O
assert len(R)==22 and sum(sizes)==9408

def reduce(t):
 s={v:j for j,v in enumerate(t[0])};return tuple(sorted(tuple(s[x]for x in r)for r in t))
def perm(t,P):
 z=[[0]*N for _ in range(N)]
 for i,r in enumerate(t):
  for j,k in enumerate(r):
   p=(i,j,k);z[p[P[0]]][p[P[1]]]=p[P[2]]
 return tuple(map(tuple,z))
def trades(t):
 for i,j in combinations(range(N),2):
  p={v:k for k,v in enumerate(t[j])};vis=set()
  for a in range(N):
   if a in vis:continue
   cyc=[a];b=p[t[i][a]]
   while b!=a:cyc.append(b);b=p[t[i][b]]
   vis.update(cyc);assert len(cyc)>=2
   z=[list(r)for r in t]
   for b in cyc:z[i][b],z[j][b]=z[j][b],z[i][b]
   yield tuple(map(tuple,z)),len(cyc)-1,i,j,cyc
E=[]
for t in R:
 d={}
 for P in permutations(range(3)):
  Q=tuple(P.index(i)for i in range(3))
  for u,w,i,j,cyc in trades(perm(t,P)):
   f=MP[reduce(perm(u,Q))]
   if f not in d or w<d[f][0]:d[f]=(w,P,i,j,cyc)
 E.append(d)
d={0:6,4:9};hist={0:None,4:None};H=[(6,0),(9,4)]
while H:
 dis,k=heapq.heappop(H)
 if dis!=d[k]:continue
 for j,tr in E[k].items():
  if dis+tr[0]<d.get(j,100):
   d[j]=dis+tr[0];hist[j]=(k,tr);heapq.heappush(H,(d[j],j))

def F(t,sub):
 n=len(t); N=4*n*n
 mat=np.zeros((N,N),np.int64)
 for ci,(U,b,c) in enumerate(product(combinations(range(4),3),range(n),range(n))):
  for x,y,z in permutations(U):
   mat[(x*n+t[sub[y]].index(c))*n+t[sub[z]][b],ci]+=(-1)**((x>y)+(x>z)+(y>z))
 return mat
def rank(m,p=101):
 m%=p; r=0
 for j in range(len(m[0])):
  idx=np.flatnonzero(m[r:,j])
  if not len(idx):continue
  k=r+idx[0]
  if k!=r:m[[k,r]]=m[[r,k]]
  m[r+1:,j:]=(m[r+1:,j:]-(m[r+1:,j,None]*pow(int(m[r,j]),-1,p)%p)*m[r,j:])%p
  r+=1
 return r


C=tuple(tuple((i+j)%6 for j in range(6)) for i in range(6))
G=tuple(tuple(3*((i//3)^(j//3))+(i%3+(-1)**(i//3)*(j%3))%3 for j in range(6)) for i in range(6))
assert MP[reduce(C)]==0 and MP[reduce(G)]==4
expected_upper=(6,7,8,9,9,10,11,11,11,12,10,11,11,10,9,11,8,9,8,10,11,10)
expected_pivots=(60,78,100,108,108,124,124,108,126,130,108,126,116,122,118,130,94,118,94,122,116,114)
assert tuple(d[i] for i in range(22))==expected_upper
exact=[]
for i,t in enumerate(R):
    pivots,U=max((rank(F(t,U)),U) for U in combinations(range(6),4))
    assert rank(F(t,U),103)==pivots==expected_pivots[i]
    lower=next(r for r in range(6,13) if 2*r*(r-1)>=pivots)
    if lower==d[i]: exact.append(i)
    print(f"{i:2} {sizes[i]:4} {pivots:3} {lower:2} {d[i]:2}", "/".join("".join(map(str,row)) for row in t))
assert exact==[0,1,2,14,16,17,18]
print("22 isotopy classes, 9408 reduced squares, and seven sharp rank intervals.")
