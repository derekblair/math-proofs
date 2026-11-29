from itertools import product
from collections import deque
# Exhaustively audit rational-count terminal selection in every small cycle mask.
c=0
for n in range(3,12):
    for mask in product((0,1),repeat=n):
        if 2*sum(mask)>=n:continue
        for d in range(1,n):
            assert any(not mask[i] and not mask[(i+d)%n] for i in range(n))
            c+=1
print(c,'exact rotation-compatible good-terminal choices')
# Separate geometric disqualification control: a cycle with six short-return
# bad terminals and literal independent off-cycle binary neighborhoods elsewhere.
n=31;r=4
G=[set() for _ in range(n)]
def add(x,y):
    assert x!=y
    G[x].add(y);G[y].add(x)
def fresh(x):
    y=len(G);G.append(set());add(x,y);return y
for i in range(n):add(i,(i+1)%n)
pairs=[(0,12),(4,17),(7,23)]
for x,y in pairs:
    v=fresh(x);add(v,y)
skip=set(sum((list(z) for z in pairs),[]));T={}
for i in set(range(n))-skip:
    p=[fresh(i)]
    for _ in range(r-1):p=[fresh(x) for x in p for _ in (0,1)]
    T[i]=p
B=[];N={}
for s in range(n):
    Q=deque([(s,0)]);pos={s:0};bad=False
    while Q:
        x,d=Q.popleft()
        for y in G[x]:
            if y<n:
                if x>=n and y!=s and d+1<=2*r+2:bad=True
                continue
            if d<2*r+1 and y not in pos:pos[y]=d+1;Q.append((y,d+1))
    # Included off-cycle vertices at distance ≤r.
    if bad:B.append(s)
    else:N[s]={x for x,d in pos.items() if d<=r}
assert set(B)==skip
assert len(set().union(*N.values()))==sum(map(len,N.values()))
Gd=list(sorted(N));ex={Gd[1], T[Gd[2]][1], T[Gd[3]][4], T[Gd[3]][7],T[Gd[4]][0]}
dirty={s for s in N if N[s]&ex}
assert len(dirty)==4 and len(dirty)<=len(ex)
assert len(set(N)-dirty)>=n-len(B)-len(ex)
print('literal independent root-escape neighborhoods:',len(N),'good roots;',len(dirty),'contaminated by',len(ex),'sample defects')
