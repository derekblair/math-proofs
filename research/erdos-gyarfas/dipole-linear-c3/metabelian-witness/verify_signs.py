from collections import Counter
from itertools import combinations
from magnus import INITIAL,step

AB=(0,1,0,1,0,1,2,0,1,0,2,0,1,2,1,2)
PLUS=(0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2)
MINUS=(0,1,0,1,0,1,2,0,1,2,1,0,2,0,1,2)
def lift(w):
    v=[INITIAL]
    for e in w:v.append(step(v[-1],e))
    assert v[0][:3]==v[-1][:3]
    return v
def pol(f,g,xx):
    flow=Counter(dict(g));flow.subtract(dict(f))
    flow={k:n for k,n in flow.items() if n}
    cells=[]
    for i in {a for a,b,c in flow if c==1}:
        ys=[j for u,j,k in flow if u==i and k==1]
        h=0
        for j in range(min(ys),max(ys)+1):
            h+=flow.get((i,j,1),0)
            if h:cells.append((i,j,h))
        assert h==0
    back=Counter()
    q=Counter()
    for i,j,c in cells:
        back[(i,j,1)]+=c;back[(i+1,j,2)]+=c
        back[(i,j+1,1)]-=c;back[(i,j,2)]-=c
        q[i%2,j]+=c*(xx if (i//2)%2 else 1)
    assert {k:n for k,n in back.items() if n}==flow
    return {ex:c for ex,c in q.items() if c}
t=lift(AB)
assert len(set(s[:3] for s in t[:-1]))==16
for x in (-1,1):
    t=lift(PLUS if x==1 else MINUS)
    assert pol(t[0][3],t[-1][3],x)=={}
    local=0;maxdist=0
    for (u,a,b,f),(v,c,d,g) in combinations(t[:-1],2):
        if u!=v:continue
        dist=abs(a-c)+abs(b-d)
        maxdist=max(maxdist,dist)
        if not dist:
            assert sum(map(abs,pol(f,g,x).values()))==1
            local+=1
    assert local==3 and maxdist<=4
    print('verified X squared sign',x,'three unit collisions; L1 diameter',maxdist)
t=lift(AB)
assert max(abs(a-c)+abs(b-d) for (u,a,b,f),(v,c,d,g) in combinations(t[:-1],2) if u==v)<=4
print('abelian branch: simple length 16 under the same short-relation hypothesis')
