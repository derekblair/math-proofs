from itertools import product
from pathlib import Path
import json
from collections import deque
E=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|{tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
adj=[set()for _ in range(10)];Tadj=[set()for _ in range(10)]
for a,b in E:adj[a].add(b);adj[b].add(a)
for a,b in T:Tadj[a].add(b);Tadj[b].add(a)
def autos(P=(),left=frozenset(range(10))):
 if not left:
  yield P;return
 i=len(P)
 for k in sorted(left):
  if all((j in adj[i])==(P[j]in adj[k]) for j in range(i)):
   yield from autos(P+(k,),left-{k})
A=list(autos());assert len(A)==120
chords=[e for e in E if e not in T]
def trans(v,p):
 h={}
 for (a,b),c in zip(chords,v):
  h[p[a],p[b]]=c;h[p[b],p[a]]=-c
 V={0:0};todo=deque([0])
 while todo:
  a=todo.popleft()
  for b in Tadj[a]:
   if b not in V:V[b]=V[a]+h.get((a,b),0);todo.append(b)
 return tuple((V[a]+h.get((a,b),0)-V[b])%3 for a,b in chords)
P=set(product(range(3),repeat=6));P.discard((0,)*6);R=[]
while P:
 w=min(P);O={tuple((e*z)%3 for z in trans(w,p))for e in (1,-1)for p in A}
 R.append(w);P-=O
C=json.loads(Path(__file__).with_name('charts.json').read_text())
assert [tuple(v)for v,_ in C]==R

def cover(v):
    lab=dict(zip(chords,v))
    E1=[(3*a+s,3*b+(s+lab.get((a,b),0))%3)
        for a,b in E for s in range(3)]
    p=list(range(30))
    def find(u):
        while p[u]!=u:u=p[u]
        return u
    X={};j=0
    for a,b in E1:
        assert (a,b) not in X and (b,a) not in X
        u,w=find(a),find(b)
        if u==w:k=j;j+=1
        else:p[w]=u;k=-1
        X[a,b]=(k,1)
        X[b,a]=(k,-1)
    assert len({find(a) for a in range(30)})==1 and j==16
    return X

from itertools import product
c=json.loads(Path(__file__).with_name('compressed.json').read_text())
assert [x['first'] for x in c]==[list(v)for v in R]
for i,row in enumerate(c):
    a=row['basis']; r=len(a);coeffs=row['coeffs']; forms=row['forms']; cycles=row['cycles']
    assert 1<=r<=5 and len(forms)==len(cycles)==len(coeffs)
    X=cover(row['first'])
    for coeff,F,w in zip(coeffs,forms,cycles):
        assert len(w) in (8,16) and len(w)==len(set(w))
        V=[0]*16
        for x,y in zip(w,w[1:]+w[:1]):
            k,s=X[x,y]
            if k!=-1:V[k]=(V[k]+s)%3
        V=[v if next((t for t in V if t),1)==1 else (-v)%3 for v in V]
        assert V==F
        assert len(coeff)==r
        assert [sum(x*y for x,y in zip(coeff,v))%3 for v in zip(*a)]==F
    assert all(any(sum(x*y for x,y in zip(w,k))%3==0 for k in coeffs)for w in product(range(3),repeat=r))
    print(i,'rank',r,'circuits',len(cycles),flush=True)
print(sum(len(x['cycles'])for x in c),'circuits; compact subspaces independently replayed')
