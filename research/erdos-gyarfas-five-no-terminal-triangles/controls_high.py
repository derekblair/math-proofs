from itertools import combinations
from pathlib import Path
from random import Random
from peel_spectra import D,bounds
from five_tree import fits5,positioned5,P5

def raw_pred(S):
 if not bounds(S) or any(v+2 in D for v in S):return False
 if not all(any(v+j in D for v in S) for j in (-1,0,1)):return False
 sums={a+b for a,b in combinations(S,2)}
 if not (any(x+1 in D for x in sums) and any(x-1 in D for x in sums)):return False
 L=S[-1]
 return L-1 in S or any(L-j+1 in S and L-j+2 in S and j not in D and j+1 not in D for j in range(5,L))

brute={S for S in combinations(range(3,25),5) if raw_pred(S)}
actual={tuple(map(int,r.split())) for r in Path('HIGH_RAW_CPP.txt').read_text().splitlines() if int(r.split()[-1])<=24}
assert actual==brute

G=Random(3)
for _ in range(1000):
 m=G.randrange(5);q=[x for x in range(5) if x!=m];G.shuffle(q)
 w=[G.randrange(6) for _ in range(5)]
 a,b=G.randrange(5),G.randrange(5)
 lab={q[0]:0,q[1]:0,m:1,q[2]:2,q[3]:2};pos=[0,a,a+b]
 X={(i,j):w[i]+w[j]+abs(pos[lab[i]]-pos[lab[j]]) for i,j in P5}
 assert fits5(X)

S=(7,8,9,11,13);L=S[-1]
T=((0,5,2),(1,5,1),(2,6,1),(3,7,1),(4,7,2),(5,6,1),(6,7,1))
V=(0,3,6,9,12)
assert any(V==a and T==b for a,_,__,b in positioned5(L,{L-z for z in S}))
A=[{} for i in range(17)]
def q(i):return V[i] if i<5 else 14+i-5
def add(u,v,w):A[u][v]=A[v][u]=w
for i in range(L):add(i,i+1,1)
for i,j,w in T:add(q(i),q(j),w)
def paths(u,v,seen):
 if u==v:yield 0;return
 for z,w in A[u].items():
  if z not in seen:
   for a in paths(z,v,seen|{z}):yield a+w
assert set(paths(0,L,{0}))=={7,9,11,13}
cycles=set()
for u in range(17):
 for v,w in list(A[u].items()):
  if u<v:
   del A[v][u];del A[u][v]
   cycles.update(w+a for a in paths(u,v,{u}))
   add(u,v,w)
assert cycles=={6,10,14,18}
print('Independent small-window arithmetic:',len(brute),'profiles; 1,000 positive five-tree metric controls; one literal feasible five-contact spine-tree (not degree-complete).')
