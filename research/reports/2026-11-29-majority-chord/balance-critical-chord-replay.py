from fractions import Fraction as F
from random import Random
from itertools import combinations

def marg(P):
 n=len(P);N=1<<n
 S=[0]*N;S[-1]=1
 D=[0]*N;D[0]=1
 nxt=[[] for _ in range(N)]
 for m in range(N-2,-1,-1):
    for v in range(n):
      b=1<<v
      if not m&b and P[v]&m==P[v] and S[m|b]:
        nxt[m].append(v);S[m]+=S[m|b]
 if not S[0]:return
 C=[[0]*n for _ in range(n)]
 for m in range(N):
    if not D[m]:continue
    for v in nxt[m]:
      b=1<<v;M=m|b;D[M]+=D[m]
      mul=D[m]*S[M]
      for y in range(n):
        if not M>>y&1:C[v][y]+=mul
 return S[0],C

def check(P):
 e,C=marg(P);n=len(P)
 score=[sum(C[x][y]*2>e for y in range(n)) for x in range(n)]
 order=tuple(sorted(range(n),key=lambda v:-score[v]))
 if sorted(score)!=list(range(n)):return
 if not all(3*C[x][y]>2*e for x,y in zip(order,order[1:])):return
 if not any(3*min(C[x][y],C[y][x])>=e for x,y in combinations(range(n),2)):return
 return e,C,order

def close(P):
 for i in range(len(P)):
    for j in range(i):
        if P[i]>>j&1:P[i]|=P[j]
 return P

from itertools import permutations

def critical(P,x,y):
 n=len(P)
 if P[x]>>y&1 or P[y]>>x&1:return False
 S=lambda a:sum(1<<v for v in range(n) if P[v]>>a&1)
 return P[x]&~P[y]==0 and S(y)&~S(x)==0

def literal(P):
 n=len(P);m=0;C=[[0]*n for _ in range(n)]
 for q in permutations(range(n)):
    pref=0
    for u in q:
        if P[u]&~pref:break
        pref|=1<<u
    else:
        m+=1
        for i,u in enumerate(q):
            for v in q[i+1:]:C[u][v]+=1
 return m,C

P=(0,1,0,0,3,0,59,13,123);e,C=literal(P)
assert (e,C)==marg(P)
order=(0,3,2,1,5,4,6,7,8)
assert all(2*C[x][y]>e for i,x in enumerate(order) for y in order[i+1:])
adj=[C[y][x] for x,y in zip(order,order[1:])]
top=max(C[y][x] for i,x in enumerate(order) for y in order[i+1:])
assert (e,max(adj),top)==(566,280,282)
pairs=[(x,y) for i,x in enumerate(order) for y in order[i+1:] if C[y][x]==top]
print('exact n9 obstruction',e,adj,top,pairs)
assert all(not critical(P,x,y) for x,y in pairs)
counts=0; seen0=0;guards=0;example=None
for n in range(2,7):
 es=list(combinations(range(n),2));seen=set()
 for s in range(1<<len(es)):
    P=[0]*n
    for i,(a,b) in enumerate(es):
        if s>>i&1:P[b]|=1<<a
    P=tuple(close(P))
    if P in seen:continue
    seen.add(P);e,C=marg(P);seen0+=1
    for x in range(n):
      for y in range(n):
       if x!=y and critical(P,x,y):
        for z in range(n):
         if z!=x and z!=y:
          assert 2*C[y][x]<=C[z][x]+C[y][z],(P,x,y,z)
          counts+=1
    num=[sum(C[x][y]*2>e for y in range(n)) for x in range(n)]
    if sorted(num)!=list(range(n)):continue
    O=sorted(range(n),key=lambda v:-num[v])
    comp=lambda x,y:bool(P[x]>>y&1 or P[y]>>x&1)
    if not all(critical(P,x,y) or comp(x,y) or not any(not comp(x,z) and not comp(y,z) for z in O[i+1:j])
       for i,x in enumerate(O) for j,y in enumerate(O) if j>i):continue
    guards+=1
    assert max(C[y][x] for x,y in zip(O,O[1:]))==max(C[y][x] for i,x in enumerate(O) for y in O[i+1:])
    if example is None:
     width=max(len(S) for S in [D for k in range(n+1) for D in combinations(range(n),k)] if not any(comp(u,v) for u,v in combinations(S,2)))
     other=any(sum(comp(u,v) for u,v in combinations(S,2))==2 or all(sum(comp(u,v) for v in S if u!=v)==1 for u in S)
        for S in combinations(range(n),4)) # filter below using full induced forbidden
     notsemi=any((g:= [sum(comp(u,v) for v in S if u!=v) for u in S]) and sorted(g) in [[1,1,1,1],[0,2,2,2]] for S in combinations(range(n),4))
     def con(rel):
       A={0}
       for _ in range(n):A|={v for u in A for v in range(n) if v!=u and rel(u,v)}
       return len(A)==n
     if width>=3 and notsemi and con(comp) and con(lambda a,b:not comp(a,b)):example=(P,e,O,width)
print(seen0,counts,guards,'guard example',example)

def literal_defects(P,x,y,z):
    m=[0,0,0,0]
    for q in permutations(range(len(P))):
        prefix=0
        for v in q:
            if P[v]&~prefix:break
            prefix|=1<<v
        else:
            r=[q.index(v) for v in range(len(P))]
            if r[y]<r[x]:m[0]+=1
            if r[z]<r[x]:m[1]+=1
            if r[y]<r[z]:m[2]+=1
            if any((P[x]>>v&1 and r[y]<r[v]) or (P[v]>>y&1 and r[v]<r[x]) for v in range(len(P))):
                assert r[y]<r[x]
                m[3]+=1
    assert 2*m[0]-m[3]<=m[1]+m[2]
    return m
P=(0,1,0,0,3,0,59,13,123)
print("n9 local defect counts",literal_defects(P,2,5,1))
rng=Random(9731)
for _ in range(350):
 n=rng.randrange(3,8);P=close([rng.randrange(1<<i) for i in range(n)])
 x,y,z=rng.sample(list(range(n)),3)
 if not(P[x]>>y&1 or P[y]>>x&1):literal_defects(P,x,y,z)
