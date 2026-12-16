from itertools import combinations
from random import Random
R=Random(43703)
C=0
for n in range(4,24):
    for _ in range(50):
        shore=[R.randrange(2) for i in range(n)]
        E=[(x,y) for x,y in combinations(range(n),2) if shore[x]!=shore[y] and R.randrange(4)==0]
        # Add some same-shore edges only if they do not create triangles.
        for x,y in combinations(range(n),2):
            if shore[x]==shore[y] and R.randrange(8)==0 and not any(tuple(sorted((x,z))) in E and tuple(sorted((y,z))) in E for z in range(n) if z not in (x,y)):
                E.append((x,y))
        Z={v for v in range(n) if sum(v in e for e in E)<3}
        X={v for v in range(n) if R.randrange(2)}
        ne=[set()for _ in range(n)]
        for x,y in E:ne[x].add(y);ne[y].add(x)
        tr=[{i,j,k} for j in range(n) for i,k in combinations(ne[j],2)]
        assert all(i not in ne[k] for j in range(n) for i,k in combinations(ne[j],2))
        moves=[{i} for i in range(n)]+tr
        count=lambda S: sum((x in S)!=(y in S)for x,y in E)
        t=0
        while True:
            m=next((T for T in moves if count(X^T)>count(X)),None)
            if m is None:break
            X^=m;t+=1
        assert t<=len(E)
        h=[{u for u in ne[v] if (u in X)!=(v in X)} for v in range(n)]
        assert all(len(h[v])>=2 for v in set(range(n))-Z)
        bad={v for v in set(range(n))-Z if len(h[v])==2}
        assert all(h[v]-bad for v in bad)
        d=max(map(len,ne))
        assert len(bad)<=d*(n-len(bad))
        C+=1
print(C,'literal triangle-free graphs, locally maximal flips and degree-two discharge controls')
