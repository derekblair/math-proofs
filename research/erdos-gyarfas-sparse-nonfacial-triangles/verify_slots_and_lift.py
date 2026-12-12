from itertools import product,combinations
def adj(x,y,n):return (x-y)%n in (1,n-1)
worst=0; cases=0
for row in product(range(3),repeat=7):
    p,h,d=([i for i,x in enumerate(row) if x==t] for t in (0,1,2))
    if len(p)>2 or not h or not d:continue
    b=sum(not adj(x,y,7) for x in h for y in d)
    d0=sum(all(adj(x,y,7) for x in h) for y in d)
    assert b>=2 and len(d)<=2*b and d0<=2
    cases+=1
assert cases==1190
cases2=0
for row in product(range(3),repeat=6):
    p,h=([i for i,x in enumerate(row) if x==t] for t in (0,1))
    if any(adj(x,y,6) for x,y in combinations(p,2)):continue
    c=sum(adj(x,y,6) for x in p for y in h)
    q=sum(not adj(x,y,6) for x,y in combinations(h,2))
    assert len(p)+len(h)<=3+c+q
    cases2+=1
print(cases,cases2)
def add(N,x,y):N[x].add(y);N[y].add(x)
def cycles(G):
    out=set()
    for r in range(len(G)):
        s=[(r,)]
        while s:
            w=s.pop()
            if len(w)>=3 and r in G[w[-1]]:out.add(len(w))
            if len(w)<16:
                s.extend(w+(j,) for j in G[w[-1]] if j>r and j not in w)
    return out
for k in (1,2,3,5):
    N=[set() for _ in range(14*k)]
    def I(r,x,s):return (r*k+s%k)*7+x
    for r,s in product(range(2),range(k)):
        for x in range(7):
            add(N,I(r,x,s),I(r,(x+1)%7,s+(x==6)))
    for s in range(k):add(N,I(0,0,s),I(1,0,s))
    if k==1:assert cycles(N)=={7}
    else:assert 16 in cycles(N)
print("band controls PASS")
