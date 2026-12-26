from collections import Counter,defaultdict
from itertools import combinations, product
from math import factorial,prod
from random import Random
from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):
    from bip import part,blocks,kernel,hist
assert len(hist)==12
K5=set(combinations(range(5),2))
count=0; coeff=0
def partition5(a):
    if len(a)==10:
        if max(a)==4: yield a
        return
    for z in range(min(5,max(a)+2)):
        yield from partition5(a+[z])
for a in partition5([0]):
    if set(tuple(sorted((a[i],a[(i+1)%10]))) for i in range(10))==K5:
        count+=1
        coeff+=prod((-1)**(r-1)*factorial(r-1) for r in Counter(a).values())
assert (count,coeff)==(22,-22)
print('literal unrestricted K5 quotient: 22 partitions, coefficient -22 PASS')

P=[];p5=list(part(5))
for e in p5:
 for o in p5:
    a=[z for u,v in zip(e,o) for z in (u,v+5)]
    es=Counter(tuple(sorted((a[i],a[(i+1)%10]))) for i in range(10))
    c=prod((-1)**(r-1)*factorial(r-1) for r in Counter(a).values())
    P.append((es,c))
    union=Counter()
    for V,E in blocks(list(es)):
      for v in V:
        todo=V-{v}
        if not todo:continue
        safe={next(iter(todo))}
        while True:
            nxt=safe|{w for u in safe for w in todo if tuple(sorted((u,w))) in E}
            if nxt==safe:break
            safe=nxt
        assert safe==todo,(V,E,v)
      for ed in E:union[ed]+=1
    assert set(union)==set(es) and set(union.values())=={1}
assert len(P)==2704
print('2704 side-constrained partitions, exact block coverage and 12 core supports PASS')

rng=Random(6918)
def hom(E,W):
    V={v for e in E for v in e}; order=[min(V)]; S=set(order)
    while V-S:
        v=max((u for u in V-S),key=lambda u:sum(u in e and any(x in S for x in e) for e in E))
        order.append(v);S.add(v)
    back=[[(v,E[tuple(sorted((u,v)))]) for v in order[:i] if tuple(sorted((u,v))) in E]
          for i,u in enumerate(order)]
    a={}
    def f(i):
        if i==len(order):return 1
        u=order[i]
        cand=range(len(W)) if not i else W[a[back[i][0][0]]].keys()
        ans=0
        for x in cand:
            a[u]=x
            v=prod(W[x].get(a[z],0)**p for z,p in back[i])
            if v:ans+=v*f(i+1)
        return ans
    return f(0)
for n in (8,10,12):
  for _ in range(3):
    W=[{} for _ in range(n)]
    for i in range(n):
        j=(i+1)%n;W[i][j]=W[j][i]=rng.choice([-3,-2,-1,1,2,3])
    if n==12:W[0][3]=W[3][0]=-2
    def walk(start,a):
        if len(a)==10:return W[a[-1]].get(start,0)*prod(W[u][v] for u,v in zip(a,a[1:]))
        return sum(walk(start,a+[v]) for v in W[a[-1]] if v not in a)
    assert sum(walk(u,[u]) for u in range(n))==sum(c*hom(E,W) for E,c in P)
print('nine signed sparse order-8/10/12 paired-parity Mobius controls PASS')

def rand(n):
    return [[rng.randrange(-3,4) if rng.randrange(3) else 0 for j in range(n)] for i in range(n)]
n=3
for k in (2,3):
  for _ in range(600):
    A=[rand(n) for i in range(k)];B=[rand(n) for i in range(k)]
    E=[rand(n) for i in range(4)]
    T=tuple(product(range(n),repeat=k))
    SX={(t,x):sum(E[0][u][x]*prod(A[i][u][t[i]] for i in range(k)) for u in range(n)) for t in T for x in range(n)}
    SZ={(t,z):sum(E[3][z][v]*prod(B[i][v][t[i]] for i in range(k)) for v in range(n)) for t in T for z in range(n)}
    middle=lambda x,z:sum(E[1][x][y]*E[2][y][z] for y in range(n))
    end=lambda u,v:sum(E[0][u][x]*middle(x,z)*E[3][z][v] for x in range(n) for z in range(n))
    short=lambda i,u,v:sum(A[i][u][t]*B[i][v][t] for t in range(n))
    plain=sum(end(u,v)*prod(short(i,u,v) for i in range(k)) for u in range(n) for v in range(n))
    lifted=sum(SX[t,x]*middle(x,z)*SZ[t,z] for t in T for x in range(n) for z in range(n))
    selective=sum(sum(SX[t,x]*E[1][x][y] for x in range(n))*
                  sum(SZ[t,z]*E[2][y][z] for z in range(n)) for t in T for y in range(n))
    assert plain==lifted==selective
print('1200 signed theta literal/tuple lift/selective closure controls PASS')

for _ in range(1000):
    C11,C12,C21,C22,D1,D2,F1,F2=[rand(n) for i in range(8)]
    Qa=lambda a,c:sum(D1[a][x]*D2[c][x] for x in range(n))
    Qb=lambda b,d:sum(F1[x][b]*F2[x][d] for x in range(n))
    plain=sum(C11[a][b]*C12[a][d]*C21[c][b]*C22[c][d]*Qa(a,c)*Qb(b,d)
        for a,b,c,d in product(range(n),repeat=4))
    G={(a,b):C11[a][b] for a,b in product(range(n),repeat=2) if C11[a][b]}
    L={((a,b),c):w*C21[c][b]*Qa(a,c) for (a,b),w in G.items() for c in range(n)}
    R={((a,b),d):C12[a][d]*Qb(b,d) for (a,b),w in G.items() for d in range(n)}
    assert sum(L[g,c]*R[g,d]*C22[c][d] for g in G for c,d in product(range(n),repeat=2))==plain
print('1000 signed K3,3-e lifted actual-edge triangle controls PASS')
