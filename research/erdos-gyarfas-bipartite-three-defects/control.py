from itertools import combinations, product
from collections import Counter

def stable(a,b):return min(a,b),max(a,b)

def lens(n,E):
    A=[set() for _ in range(n)]
    for a,b in E:
        assert a<b
        A[a].add(b);A[b].add(a)
    S=set()
    def dfs(r,u,seen):
        if r in A[u] and len(seen)>2:S.add(len(seen))
        for v in A[u]:
            if v>r and v not in seen:dfs(r,v,seen|{v})
    for r in range(n):dfs(r,r,{r})
    return S

def degree(n,E):return [sum(i in e for e in E) for i in range(n)]

def fuse(n,E,x):
    f={i:(x if i==x else n+i-(i>x)) for i in range(n)}
    return E|{stable(f[a],f[b]) for a,b in E},f

def repair(n,E,D,cut):
    if not D:return n,E
    if len(D)==1:return 2*n-1,fuse(n,E,D[0])[0]
    if len(D)==2 and (D[0]<cut)!=(D[1]<cut):
        F,f=fuse(n,E,D[0])
        return 2*n-1,F|{stable(D[1],f[D[1]])}
    x,y=next((x,y) for x,y in combinations(D,2) if (x<cut)==(y<cut))
    F=E|{stable(x,y)}
    rem=[v for v in D if v not in (x,y)]
    return repair(n,F,rem,cut)

rhist=Counter()
scount=0
for c,d in [(2,2),(2,3),(2,4),(3,3),(3,4)]:
    n=c+d
    es=list(product(range(c),range(c,n)))
    for mask in range(1<<len(es)):
        E={p for i,p in enumerate(es) if mask>>i&1}
        L=lens(n,E)
        deg=degree(n,E)
        if min(deg)>=2 and deg.count(2)<=3:
            Ds=[i for i in range(n) if deg[i]==2]
            k,F=repair(n,E,Ds,c)
            assert k<=2*n-1 and min(degree(k,F))>=3
            assert {z for z in lens(k,F) if z%2==0}<=L
            rhist[len(Ds)]+=1
        if (c,d)!=(3,3):continue
        for color in [range(c),range(c,n)]:
            for m in range(2,len(color)+1):
                for K in combinations(color,m):
                    G=E|{stable(n,z) for z in K}
                    lg=lens(n+1,G)
                    for x in K:
                        F=E|{stable(x,z) for z in K if x!=z}
                        assert {z for z in lens(n,F) if z%2==0}<=lg
                        scount+=1
assert rhist[0] and rhist[1] and rhist[2] and rhist[3]
assert scount==9216
print("REPAIR EVEN-LENGTH CONTAINMENT",sorted(rhist.items()))
print("STAR EVEN-LENGTH CONTAINMENT",scount)
