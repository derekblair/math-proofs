from base import V,E,pairings,transform
from shapes import *
from collections import defaultdict
from itertools import permutations,product
import sys

def cosets(K):
    return tuple(sorted({coset(K,x)for x in G}))
def coset(K,x):
    return min(x^t for t in G if K>>t&1)
def labels(S):
    coords=tuple((i,x) for i,K in enumerate(S)for x in cosets(K))
    index={z:i for i,z in enumerate(coords)}
    P=[tuple(index[i,coset(S[i],x^g)]for i,x in coords)for g in G]
    return coords,index,P

def admissible(S):
    coords,index,P=labels(S)
    ob={};n=0
    for e in E:
        if e in ob:continue
        for p in P:ob[tuple(sorted(p[i]for i in e))]=n
        n+=1
    assert len(ob)==66
    A=[];seen=set()
    for M in pairings(V):
        if M in seen:continue
        O=tuple(sorted(set(transform(M,p)for p in P)))
        seen.update(O)
        F=tuple(e for M in O for e in M)
        if len(F)==len(set(F)):A.append((sum(1<<j for j in {ob[e]for e in F}),O))
    assert len(seen)==10395
    return n,A

def normalizers(S):
    coords,index,P=labels(S)
    bins=defaultdict(list)
    for i,K in enumerate(S):bins[K].append(i)
    for A in GL:
       target=tuple(move(K,A)for K in S)
       if sorted(target)!=list(S):continue
       for blocks in product(*(tuple(permutations(bins[K]))for K in bins)):
        choices={K:iter(B)for K,B in zip(bins,blocks)}
        perm=tuple(next(choices[k])for k in target)
        for offs in product(*(cosets(k)for k in target)):
         if any(tuple(coset(k,t^g)for k,t in zip(target,offs))<offs for g in G[1:]):continue
         yield tuple(index[perm[i],coset(target[i],A[x]^offs[i])]for i,x in coords)

def data(S):
    n,T=admissible(S)
    if not T:return n,T,[()]
    lookup={F:i for i,(_,O)in enumerate(T)for F in O}
    H=set()
    for p in normalizers(S):
        q=tuple(lookup[transform(O[0],p)]for _,O in T)
        assert len(set(q))==len(q)
        H.add(q)
    return n,T,sorted(H)

def emit(path):
    _,C=all_shapes()
    with open(path,'w')as out:
      print(len(C),file=out)
      for j,S in enumerate(C):
        n,T,A=data(S)
        print(j,n,len(T),len(A),file=out)
        for mask,_ in T:print(mask,file=out)
        for q in A:print(*q,file=out)
        print(j,S,n,len(T),len(A),file=sys.stderr,flush=True)
def decode(path):
    _,C=all_shapes()
    TS=[admissible(S)[1]for S in C]
    for row in open(path):
      ty,*ids=map(int,row.split())
      F=tuple(sorted(M for i in ids for M in TS[ty][i][1]))
      assert sorted(e for M in F for e in M)==list(E)
      print(ty,*(u for M in F for e in M for u in e))
if __name__=='__main__':
    if sys.argv[1]=='emit':emit(sys.argv[2])
    else:decode(sys.argv[2])
