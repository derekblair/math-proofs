"""Exhaust all triangle-factor completions of the fixed switched crossing chart."""
from collections import defaultdict,Counter
from itertools import combinations,permutations
from pathlib import Path
import json

import sys
D=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'HELD-NONSPLIT.json').read_text())
B,H=D['base'],D['held']
allp=(1<<27)-1
def mask(T):return sum(1<<i for i in T)
F=[tuple(t) for R in B[:9]for t in R]
J={t:r for r,R in enumerate(H)for t in map(tuple,R)}
E={tuple(t[1:])for t in F}
M=list(map(mask,F))
nodes=0
raw=defaultdict(list)
def scout(j,left,points,used,roles,C):
 global nodes
 nodes+=1
 if not left:
  free=allp^points
  raw[free>>9].append((roles,mask(C),free&511))
  return
 for k in range(j,10-left):
  for i in range(9*k,9*k+9):
   t=1<<J[F[i]];b=M[i]
   if t&used or b&points:continue
   scout(k+1,left-1,points|b,used|t,roles|1<<k,(*C,i))
scout(0,6,0,0,0,())
print("cross DFS nodes",nodes)
A=[]
for X in combinations(range(9,27),3):
 if all(p not in E for p in combinations(X,2)):A.append(mask(x-9 for x in X))
U={x|y for x,y in combinations(A,2)if not x&y}
G=defaultdict(int)
for H in U:
 for R,C,S in raw.get(H,[]):G[R]|=C
C=Counter()
for R in range(512):
 if R.bit_count()!=6:continue
 L=sum(1<<i for i in range(81)if R>>(i//9)&1)
 C[(L^G[R]).bit_count()]+=1
 if not (L^G[R]):print("full union",R)
print('histogram missing even with freely mixing all triangle factors',C)
P=list(combinations(range(18),2));idx={p:i for i,p in enumerate(P)}
def tri(T):
 return mask(idx[e]for e in combinations([i for i in range(18)if T>>i&1],2))
AA={a:tri(a)for a in A}
LL=defaultdict(list)
for x,y in combinations(A,2):
 if x&y:continue
 for r,c,s in raw.get(x|y,[]):
  LL[r].append((c,AA[x]|AA[y],s))
def find(X):
 N=0
 for c,d,s in LL[X]:N|=c
 R=sum(1<<i for i in range(81)if X>>(i//9)&1)
 if N!=R:return
 C={i:[p for p in LL[X]if p[0]>>i&1]for i in range(81)if R>>i&1}
 counts=Counter()
 def dfs(U,W,Z):
  if not U:counts[tuple(sorted(Z))]+=1;return
  Q=min(([p for p in C[i]if U&p[0]==p[0]and not W&p[1]]for i in C if U>>i&1),key=len)
  for c,d,s in Q:dfs(U^c,W|d,(*Z,s))
 dfs(R,0,())
 print('Cross+big-edge-linear covers',X,sum(counts.values()),'small multisets',len(counts))
 assert not counts, X
for r in LL:find(r)

print("PASS: no compatible second line in any internal completion of this crossing chart.")
