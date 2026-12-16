from itertools import product
from random import Random
def solve(tree,kind,track,c):
 for d in (1,2,3):
  if d==c:continue
  G={}
  for k,(u,v,w) in enumerate(tree):
   if w in (c,d):
    G.setdefault(u,[]).append((v,k));G.setdefault(v,[]).append((u,k))
  chosen={}
  for p in track:
   stack=[(p,-1)];edges=set();nodes={p}
   while stack:
    n,old=stack.pop()
    for nxt,k in G[n]:
     if nxt==old:continue
     assert nxt not in nodes
     edges.add(k);nodes.add(nxt);stack.append((nxt,n))
   [q]=[n for n in nodes if len(G[n])==1 and n!=p]
   m=kind.get(q,-2)
   if m==-2:continue
   if m==-1 or m==0:return d,edges
   if m in chosen:return d,edges|chosen[m]
   chosen[m]=edges
 raise AssertionError('palettes both fail')
r=Random(319)
for case in range(1280):
 g=[r.randrange(0,35) for _ in range(r.randrange(5,13))]
 kind={};S=[-1]
 for n in g:S.extend([r.randrange(0,5) for _ in range(n)]+[-1])
 N=len(S);prev=r.choice((2,3));tree=[];track=[]
 for j,m in enumerate(S):
  terminal=N+2+j;kind[terminal]=m
  if m==-1:
   nxt=prev^1;assert nxt!=0;track.append(terminal)
  else:
   cand=[a for a in (1,2,3) if a!=prev and (S[j+1]!=-1 or a!=1)]
   nxt=r.choice(cand)
  tree.extend(((j,j+1,prev),(j+1,terminal,prev^nxt)));prev=nxt
 tree.append((N,N+1,prev))
 before=[0]*5
 for j,m in enumerate(S): before[max(0,m)]^=tree[2*j+1][2]
 d,es=solve(tree,kind,track,1)
 assert 0 not in es and 2*N not in es
 def clr(k):return (tree[k][2]^(d^1)) if k in es else tree[k][2]
 assert all({clr(2*j),clr(2*j+1),clr(2*j+2)}=={1,2,3} for j in range(N))
 after=[0]*5
 for j,m in enumerate(S):after[max(0,m)]^=clr(2*j+1)
 assert before==after
 assert {clr(2*(p-N-2)+1) for p in track}=={1,d}
# Exact sharp fixed-boundary example with 5 tracked cherries and four distinct outside gaps.
ans=set()
for w in product((1,2,3),repeat=8):
 q=(2,*w,3)
 if any(a==b for a,b in zip(q,q[1:])):continue
 cs=tuple(a^b for a,b in zip(q,q[1:]))
 if cs[1::2]!=(1,1,1,1):continue
 for opts in product(*(tuple(x for x in (1,2,3) if x!=c) for c in cs[::2])):
  z=0
  for a in opts:z^=a
  ans.add(z)
assert ans=={2,3}
print('1280 literal varied corridors pass all mark and boundary checks; five-track sharp local obstruction passes')
