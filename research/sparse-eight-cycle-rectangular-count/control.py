from random import Random
from itertools import product
from collections import defaultdict,Counter
from math import factorial,prod
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    from quot8 import part,blocks,out

r=Random(9973)
total=0
for _ in range(1500):
    n=[r.randint(1,5) for _ in range(6)]
    x,y=n[:2]; ww=n[2:]
    A=[{(i,z):r.randrange(-3,4) for i in range(x) for z in range(ww[k]) if r.randrange(3)}
       for k in range(4)]
    B=[{(i,z):r.randrange(-3,4) for i in range(y) for z in range(ww[k]) if r.randrange(3)}
       for k in range(4)]
    explicit=0
    for u,v in product(range(x),range(y)):
        p=[sum(A[k].get((u,z),0)*B[k].get((v,z),0) for z in range(ww[k])) for k in range(4)]
        explicit+=prod(p)
    low=defaultdict(int)
    for u in range(x):
        for zz in product(*(range(t) for t in ww)):
            low[zz]+=prod(A[k].get((u,z),0) for k,z in enumerate(zz))
    high=defaultdict(int)
    for v in range(y):
        for zz in product(*(range(t) for t in ww)):
            high[zz]+=prod(B[k].get((v,z),0) for k,z in enumerate(zz))
    L={}; R={}
    for u,v,h in product(range(ww[0]),range(ww[1]),range(y)):
        L[(u,v),h]=B[0].get((h,u),0)*B[1].get((h,v),0)
    for u,v,h in product(range(ww[2]),range(ww[3]),range(y)):
        R[h,(u,v)]=B[2].get((h,u),0)*B[3].get((h,v),0)
    paired={}
    for z in low:
        paired[z]=sum(L[z[:2],h]*R[h,z[2:]] for h in range(y))
    assert paired==high
    assert explicit==sum(v*paired[z] for z,v in low.items())
    total+=len(paired)
print('1500 signed K2,4 literals / lifted-pair products and',total,'tuple controls PASS')

P=[]
for a in part([0]):
    if any(a[i]==a[(i+1)%8] for i in range(8)):continue
    edges=Counter(tuple(sorted((a[i],a[(i+1)%8]))) for i in range(8))
    coeff=prod((-1)**(j-1)*factorial(j-1) for j in Counter(a).values())
    P.append((max(a)+1,edges,coeff))
    if max(a)==7:continue
    union=Counter()
    for V,E in blocks(list(edges)):
        for e in E: union[e]+=1
        if len(V)>2:
            for v0 in V:
                U=V-{v0}
                s={next(iter(U))}
                while 1:
                    t=s|{v for u in s for v in U if tuple(sorted((u,v))) in E}
                    if t==s:break
                    s=t
                assert s==U
    assert set(union)==set(edges) and set(union.values())=={1}
assert len(list(part([0])))==4140 and len(out)==13
print('4140 partitions,',len(P),'loop-free, all block edges and 13 support reps PASS')
for _ in range(60):
    Y=[[0]*3 for _ in range(3)]
    for i in range(3):
        for j in range(i+1,3):Y[i][j]=Y[j][i]=r.randrange(-3,4)
    inject=sum(c*sum(prod(Y[t[u]][t[v]]**k for (u,v),k in E.items()) for t in product(range(3),repeat=n))
                 for n,E,c in P)
    assert inject==0
print('60 fully expanded signed Mobius identity controls PASS')

def hom(E,n,W):
    order=[0]; S={0}
    while len(order)<n:
        u=max((x for x in range(n) if x not in S),
              key=lambda x:sum(x in e and any(y in S for y in e) for e in E))
        order.append(u);S.add(u)
    previous=[[(v,E[tuple(sorted((u,v)))]) for v in order[:i] if tuple(sorted((u,v))) in E]
              for i,u in enumerate(order)]
    a=[0]*n
    def f(i,z):
        if i==n:return z
        u=order[i]
        cand=range(len(W)) if not i else W[a[previous[i][0][0]]].keys()
        ans=0
        for x in cand:
            q=prod(W[x].get(a[v],0)**p for v,p in previous[i])
            if q:a[u]=x;ans+=f(i+1,z*q)
        return ans
    return f(0,1)

for n in (8,9,10):
    for _ in range(3):
        W=[{} for i in range(n)]
        for i in range(n):
            j=(i+1)%n; W[i][j]=W[j][i]=r.choice([-3,-2,-1,1,2,3])
        if n==9:W[0][2]=W[2][0]=-2
        def walk(first,path):
            if len(path)==8:
                return W[path[-1]].get(first,0)*prod(W[u][v] for u,v in zip(path,path[1:]))
            return sum(walk(first,path+[v]) for v in W[path[-1]] if v not in path)
        direct=sum(walk(u,[u]) for u in range(n))
        actual=sum(c*hom(E,k,W) for k,E,c in P)
        assert direct==actual
print('nine signed sparse order-8/9/10 literal Mobius cycle controls PASS')
