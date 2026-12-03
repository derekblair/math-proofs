#!/usr/bin/env python3
"""Exact weighted K4 cover classifications over five and seven sheets."""
from itertools import combinations,permutations,product
from math import lcm,gcd
from functools import reduce
import sympy as S
s=S
ES=list(combinations(range(4),2))
C=[(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,2,3),(0,1,3,2),(0,2,1,3)]
def incidence(c):
 w=[0]*6
 for x,y in zip(c,c[1:]+c[:1]):
  w[ES.index(tuple(sorted((x,y))))]+=1 if x<y else -1
 return w
Z=[incidence(c)for c in C];W=[list(map(abs,z))for z in Z]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def dy(n):return n>0 and not n&(n-1)
def nums(B):
 den=lcm(*(int(x.q)for x in B));return tuple(int(x*den)for x in B),den
SIG=[(0,1,2,3,4),(0,1,2,4,5),(0,1,4,5,6)]
def profile(G):
 out={}
 for gaps in product(range(G+1),repeat=4):
  L=[0]
  for h in gaps:L.append(L[-1]+h)
  cl=[0]
  for h in gaps:cl.append(cl[-1]+(h==G))
  for P in permutations(range(5)):
   v=tuple(1<<L[i]for i in P)
   out[v]=tuple(cl[i]for i in P)
 return out
def records(A):
 sy=s.Matrix(A.tolist()+[[1 if i==0 else 0 for i in range(6)]])
 j=0
 while not sy.det():
  j+=1
  sy=s.Matrix(A.tolist()+[[1 if i==j else 0 for i in range(6)]])
 M=sy.inv();F=[(list(r[:5]),r[5])for r in M.tolist()]
 B=[]
 for u,v in F:
  if not v:B.append(nums(u)[0])
 for u,v in F:
  if v>0:
   for x,y in F:
    if y<0:B.append(nums([v*b-y*a for a,b in zip(u,x)])[0])
 return list(set(B))
def four_records(A):
    D = 6 - A.rows
    for J in combinations(range(6), D):
        aug = A.col_join(s.Matrix([[int(i == j) for i in range(6)] for j in J]))
        if aug.det():
            break
    else:
        raise AssertionError("row rank")
    forms = [nums(row)[0] for row in aug.inv().tolist()]
    for _ in range(D):
        pos = [x for x in forms if x[-1] > 0]
        neg = [x for x in forms if x[-1] < 0]
        new = [x[:-1] for x in forms if not x[-1]]
        for p in pos:
            for n in neg:
                a = tuple(n[i]*p[-1]-p[i]*n[-1] for i in range(len(n)-1))
                f = reduce(gcd,a)
                new.append(tuple(x//f for x in a) if f else a)
        forms = list(set(new))
    return forms

IDENT=tuple(range(5))
TU=(1,2,3,4,0)
A5=[p for p in permutations(IDENT)
    if sum(p[i]>p[j] for i,j in combinations(IDENT,2))%2==0]
def inv(p):
 return tuple(p.index(i) for i in IDENT)
def chain(p,q):
 return tuple(q[v] for v in p)
def prod(c,G):
 ans=IDENT
 g=(*((IDENT,)*3),*G)
 for u,v in zip(c,c[1:]+c[:1]):
  e=g[ES.index(tuple(sorted((u,v))))]
  ans=chain(ans,e if u<v else inv(e))
 return ans
def rot(p,t):return tuple((p[(v-t)%5]+t)%5 for v in IDENT)
def permutation_types(labels):
 G=[[]for _ in range(20)]
 for j,((a,b),v) in enumerate(zip(ES,(IDENT,)*3+labels)):
  for k in IDENT:
   x=5*a+k;y=5*b+v[k]
   G[x].append((y,j));G[y].append((x,j))
 V=[0]*6;Q=set()
 def go(a,t,U,L):
  for b,j in G[a]:
   if b==t and L>=3:
    V[j]+=1;Q.add(tuple(V));V[j]-=1
   elif b>t and not(U>>b&1):
    V[j]+=1;go(b,t,U|1<<b,L+1);V[j]-=1
 for a in range(20):go(a,a,1<<a,1)
 return Q

def orbitlen(p,i):
 n=1;j=p[i]
 while j!=i:n+=1;j=p[j]
 return n
def profiles(n,g):
 orders=list(permutations(range(n)))
 for gaps in product(range(g+1),repeat=n-1):
  L=[0];C=[0]
  for h in gaps:
   L.append(L[-1]+h);C.append(C[-1]+(h==g))
  for p in orders:
   yield tuple(1<<L[i] for i in p),tuple(C[i]for i in p)

P=[tuple(W.index(list(map(abs,incidence(tuple(p[v]for v in c))))) for c in C)
   for p in permutations(range(4))]
S5=list(permutations(IDENT))
G=[(TU,p,q)for p,q in product(A5,repeat=2)
   if (p,q)==min((rot(p,r),rot(q,r)) for r in IDENT)]
assert len(G)==740
parity=[tuple(t%2 for t in row[3:]) for row in Z]
assert set(parity)==set(product(range(2),repeat=3))-{(0,0,0)}
assert all(any(dot(parity[i],v)%2 for i in ids)
           for ids in combinations(range(7),4) for v in parity)

def verify_positive(N):
    reps=sorted({min(tuple(sorted(p[i]for i in a))for p in P)
                 for a in combinations(range(7),N)})
    assert all(0 in ids for ids in reps)
    if N==4:
       reps=[t for t in reps if t not in ((0,1,2,3),(0,1,4,5))]
    cache={}
    results=[]
    for ids in reps:
        A=S.Matrix([W[i]for i in ids]);I=four_records(A)
        cap=max(sum(map(abs,z))for z in I).bit_length()
        F={b:cl for b,cl in profiles(N,cap) if all(dot(q,b)>0 for q in I)}
        K=[nums(k)[0]for k in A.nullspace()]
        j=next(j for j in combinations(range(6),N) if A[:,list(j)].det())
        Lrows=[nums(w)for w in A[:,list(j)].T.inv().tolist()]
        den=lcm(*(d for w,d in Lrows))
        residual=0
        for e in G:
            if any(orbitlen(prod(C[c],e),0)!=5 for c in ids):continue
            residual+=1
            if e not in cache:cache[e]=permutation_types(e)
            R=set()
            for v in cache[e]:
                if any(dot(k,v) for k in K):continue
                r=tuple(dot(w,[v[t] for t in j])*(den//d) for w,d in Lrows)
                if min(r)<0 or not dy(den):continue
                assert all(sum(r[i]*W[t][a] for i,t in enumerate(ids))==den*v[a]
                           for a in range(6))
                R.add(r)
            for b,cl in F.items():
                assert any(dy(dot(r,b)) and len({d for x,d in zip(r,cl)if x})==1 for r in R),(ids,e,b)
        results.append((ids,cap,len(F),residual,residual*len(F)))
    return results

def cyclic_spectrum(w,g,p):
    graph=[[]for _ in range(4*p)]
    for (u,v),z,x in zip(ES,(0,0,0)+g,w):
        for i in range(p):
            a,b=u*p+i,v*p+(i+z)%p
            graph[a].append((b,x))
            graph[b].append((a,x))
    # Direct weighted DFS, separate from the count-vector replay.
    result=set()
    def go(u,r,used,path_len,weight):
        for v,e in graph[u]:
            if v==r and path_len>=3:result.add(weight+e)
            elif v>r and not (used>>v)&1:
                go(v,r,used|1<<v,path_len+1,weight+e)
    for r in range(4*p):go(r,r,1<<r,1,0)
    return result

def verify_negatives():
    data=[
        (5,(1,1,6,6,1,57),(1,1,1),(8,8,64,64,70,60,14),31),
        (5,(5,1,1,2,2,56),(1,1,0),(8,8,58,60,64,64,6),9),
        (7,(1,2,1,1,2,29),(1,1,2),(4,4,32,32,32,34,6),71),
        (7,(1,2,16,1,239,14),(1,3,2),(4,256,32,254,32,256,258),195),
        (7,(4,3,31,1,29,476),(1,3,0),(8,64,510,506,512,512,64),232),
    ]
    for p,w,g,b,n in data:
        assert tuple(dot(w,c)for c in W)==b
        assert sum(dy(y) for y in b)==(4 if p==5 else 5)
        actual=cyclic_spectrum(w,g,p)
        assert len(actual)==n and not any(map(dy,actual))
    return len(data)

def verify_six_impossible():
    counts=[]
    assert {min(p[i]for p in P)for i in range(7)}=={0,4}
    for skip in (0,4):
        A=S.Matrix([v for i,v in enumerate(W) if i!=skip])
        I=[nums(row)[0] for row in A.inv().tolist()]
        assert max(sum(map(abs,w))for w in I)==4
        count=0
        for gaps in product(range(4),repeat=5):
            L=[0]
            for h in gaps:L.append(L[-1]+h)
            for b in set(permutations(tuple(1<<i for i in L))):
                count+=1
                assert not all(dot(t,b)>0 for t in I),(skip,b)
        counts.append(count)
    return counts

if __name__=="__main__":
    a=verify_positive(5);b=verify_positive(4)
    assert a==[((0,1,2,3,4),2,79,20,1580),((0,1,2,4,5),3,63,20,1260),((0,1,4,5,6),3,72,28,2016)]
    assert b==[((0,1,2,4),2,53,48,2544),((0,1,4,6),3,64,48,3072),((0,4,5,6),3,76,60,4560)]
    print("five",a,flush=True);print("four",b,flush=True)
    print("negative spectra",verify_negatives(),flush=True)
    c=verify_six_impossible();assert c==[367927,367927]
    print("six infeasible",c,flush=True)
