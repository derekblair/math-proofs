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


def lifted_permutations(v):
    voltage={}
    for (a,b),k in zip(chords,v):
        voltage[a,b]=k
        voltage[b,a]=-k
    for p in A:
        for c in (1,2):
            def diff(a,b):
                return voltage.get((p[a],p[b]),0)-c*voltage.get((a,b),0)
            h={0:0}
            todo=deque([0])
            while todo:
                a=todo.popleft()
                for b in Tadj[a]:
                    if b not in h:
                        h[b]=(h[a]+diff(a,b))%3
                        todo.append(b)
            if not all((h[b]-h[a]-diff(a,b))%3==0 for a,b in E):
                continue
            for t in range(3):
                yield tuple(3*p[a]+(c*s+h[a]+t)%3
                            for a,s in product(range(10),range(3)))

def action_matrices(X, automorphisms):
    tree=[[] for _ in range(30)]
    chords=[None]*16
    for (a,b),(i,s) in X.items():
        if s!=1:
            continue
        if i<0:
            tree[a].append(b)
            tree[b].append(a)
        else:
            chords[i]=(a,b)
    def path(a,b):
        todo=deque([(a,[a],-1)])
        while todo:
            v,p,t=todo.popleft()
            if v==b:
                return p
            for w in tree[v]:
                if w!=t:
                    todo.append((w,p+[w],v))
        raise AssertionError('no tree path')
    result=set()
    for p in automorphisms:
        assert sorted(p)==list(range(30))
        assert {(p[a],p[b]) for a,b in X}==set(X)
        rows=[]
        for a,b in chords:
            # Traverse the chord a -> b, then the tree path b -> a.
            W=[p[u] for u in path(b,a)]
            row=[0]*16
            for x,y in zip(W,W[1:]+W[:1]):
                j,s=X[x,y]
                if j>=0:
                    row[j]=(row[j]+s)%3
            rows.append(tuple(row))
        result.add(tuple(rows))
    return result

if __name__=='__main__':
    import sys
    i=int(sys.argv[1])
    assert i in (1,11,12) and len(R)==13
    v=R[i]
    X=cover(v)
    # Preserve the edge order used in the normalization.
    edges=[(a,b) for a,b in X if X[a,b][1]==1]
    assert len(edges)==45
    maps=action_matrices(X,lifted_permutations(v))
    assert len(maps)=={1:36,11:30,12:36}[i]
    print(len(edges),len(maps))
    for a,b in edges:
        print(a,b)
    for p in sorted(maps):
        for row in p:
            print(*row)
