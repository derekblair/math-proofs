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

def dot_zero_mask(v):
    masks=(1,0,0);size=1
    for a in v:
        masks=tuple(masks[i]|(masks[(i-a)%3]<<size)|(masks[(i-2*a)%3]<<(2*size))
                    for i in range(3))
        size*=3
    return masks[0]

FULL=(1<<3**16)-1
print(len(A),'Petersen automorphisms;',len(C),'cyclic-cover reps')
for i,(v,cycles) in enumerate(C):
    X=cover(v)
    union=0
    for w in cycles:
        assert len(w) in (8,16) and len(w)==len(set(w))
        V=[0]*16
        for a,b in zip(w,w[1:]+w[:1]):
            k,s=X[a,b]
            if k!=-1:V[k]=(V[k]+s)%3
        assert any(V)
        union|=dot_zero_mask(V)
    assert union==FULL
    print(i,len(cycles),'cycle hyperplanes cover',3**16,'assignments',flush=True)
print(sum(len(w)for _,w in C),'certified witness circuits')
