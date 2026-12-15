from itertools import combinations
from random import Random

def nodegens(x):
    a=[len(t) for t in x]; todo=[i for i,b in enumerate(a) if b<=2]
    gone=set(todo)
    for i in todo:
        for j in x[i]:
            if j not in gone:
                a[j]-=1
                if a[j]<=2:gone.add(j);todo.append(j)
    return len(gone)==len(x)

def no4(x):
    return all(len(x[i]&x[j])<=1 for i,j in combinations(range(len(x)),2))

for n,want in [(4,4),(5,6),(6,7)]:
    edges=list(combinations(range(n),2)); best=0
    for a in range(1<<len(edges)):
        if a.bit_count()<=best:continue
        g=[set() for _ in range(n)]
        for j,(x,y) in enumerate(edges):
            if a>>j&1:g[x].add(y);g[y].add(x)
        if no4(g) and nodegens(g):best=a.bit_count()
    assert best==want
print('Exact C4-free 2-degenerate edge maxima at 4,5,6: 4,6,7')

r=Random(1729)
for _ in range(1024):
    n=r.randrange(2,100); g=[set() for _ in range(n)]; back=[0]*n
    for i in range(n):
        for j in r.sample(range(i),r.randrange(min(i,2)+1)):
            g[i].add(j);g[j].add(i);back[i]+=1
    deg=list(map(len,g)); k=sum(max(0,4-d) for d in deg); s=2*n-sum(back)
    last=0
    for i in range(n+1):
        earlier=[sum(j<i for j in row) for row in g[:i]]
        p=sum(max(0,4-x) for x in earlier)
        cut=sum(deg[j]-earlier[j] for j in range(i))
        assert last<=p<=k and cut<=2*k-2*s
        last=p
    good=[a==2 and d==4 for a,d in zip(back,deg)]
    bad=good.count(False)
    assert bad<=2*k-s
print('PASS 1024 exact deficiency/edge cut/bad-position controls')
