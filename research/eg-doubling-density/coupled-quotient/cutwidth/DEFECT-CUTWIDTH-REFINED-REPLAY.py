from itertools import combinations
from random import Random
rng=Random(45171226)
cases=0
for n in range(5,25):
    for _ in range(80):
        tiles=set(); good=set(); ports={}; incoming=[0]*n
        for i in range(n-2):
            pool=[j for j in range(i+1,n) if incoming[j]<2]
            if len(pool)<2 or rng.random()<.15: continue
            tiles.add(i)
            for slot,j in enumerate(rng.sample(pool,2),1):
                incoming[j]+=1
                good.add((i,j)); ports[(i,j)]=(slot,0)
        D=set(); r=0
        for i in range(n):
            deg=sum(i in e for e in good)
            target=4 if i in tiles else rng.randrange(4,8)
            for _ in range(target-deg):
                D.add((i,n+r)); r+=1
        c=len(D)
        assert r>=3
        D|={(n+i,n+i+1) for i in range(r-1)}|{(n,n+r-1)}
        Q=good|D
        assert c==2*len(D)-3*r
        bound=max(2*c,len(D))
        for i in range(n+r+1):
            cut=sum(a<i<=b for a,b in Q)
            assert cut<=(2*c if i<=n else len(D))
        edges={((a,ports.get((a,b),(0,0))[0]),(b,0)) for a,b in Q}
        for v in tiles:
            edges.update(((v,a),(v,b)) for a,b in combinations(range(3),2))
        order=[]
        for v in range(n+r):
            vs=[(v,s) for s in range(3 if v in tiles else 1)]
            order.extend(sorted(vs,key=lambda w:sum((z[0]>v)-(z[0]<v)
                for e in edges if w in e for z in e if z!=w)))
        pos={v:i for i,v in enumerate(order)}
        assert all(sum((pos[a]<i)!=(pos[b]<i) for a,b in edges)<=bound+2
            for i in range(len(order)+1))
        cases+=1
print(f'{cases} refined incidence controls')
