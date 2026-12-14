from collections import deque
from random import Random
def girth(G):
    ans=len(G)+1
    for s in range(len(G)):
        D={s:(0,None)};Q=[s]
        for x in Q:
            d,p=D[x]
            for y in G[x]:
                if y not in D:D[y]=(d+1,x);Q.append(y)
                elif y!=p:ans=min(ans,d+D[y][0]+1)
    return ans
def make(n,E):
    G=[set()for _ in range(n)]
    for x,y in E:G[x].add(y);G[y].add(x)
    return G
def add(G,x,y):
    assert y not in G[x] and x!=y
    G[x].add(y);G[y].add(x)
def rm(G,x,y):G[x].remove(y);G[y].remove(x)
# The forbidden direct closing edge u-v would give a 6-cycle, while one
# preexisting distant interface edge can unblock it via a 2-switch.
G=make(8,[(i,i+1) for i in range(5)]+[(6,7)])
K=[x.copy() for x in G];add(K,0,5);assert girth(K)==6
rm(G,6,7);add(G,0,7);add(G,6,5);assert girth(G)>6
print('Literal blocked direct addition and legal far-interface switch: PASS')
E=[(i,(i+1)%5)for i in range(5)]+[(5+i,5+(i+2)%5)for i in range(5)]+[(i,i+5)for i in range(5)]
M=[(0,5),(1,6)]
B=[e for e in E if e not in M]
T,m,s=12,10,len(M);n=T*m
G=make(n,[(m*i+x,m*i+y) for i in range(T) for x,y in B])
for i in range(T):
    for x,y in M:add(G,m*i+y,m*((i+1)%T)+x)
assert all(len(z)==3 for z in G) and girth(G)==5
J=make(m,B)
for mask in range(1,1<<m):
    U={i for i in range(m) if (mask>>i)&1}
    if len(U)<=m//2:assert sum(len(J[x]-U)for x in U)>0
r=Random(771)
for i in range(3000):
    if i%3:
        U={x for x in range(n) if r.randrange(7)<i%7}
    else:
        a,b=r.randrange(T),r.randrange(T+1)
        U={x for x in range(n) if ((x//m)-a)%T<b}
        for _ in range(i%10):U^={r.randrange(n)}
    k=len(U);q=sum(len(G[x]&U)<3 for x in U)
    cut=sum(len(G[x]-U)for x in U)
    ct=[sum(x//m==j for x in U) for j in range(T)]
    W={x for x in range(n) if 2*ct[x//m]>=m}
    d=len(U^W)
    assert d==sum(min(x,m-x)for x in ct) and cut<=3*q
    if W and len(W)!=n:assert s<=cut+3*d
    if k>=4*m:
        A=set()
        for j in range(T):
            A|={x for x in U if x//m==j}
            if 4*len(A)>=k:break
        assert 4*len(A)>=k and 2*len(A)<=k
        assert sum(len((G[x]&U)-A) for x in A)<=2*s
print('Petersen ring:',n,'cubic vertices; 3000 literal defect/rounding/interval-cut cases')
