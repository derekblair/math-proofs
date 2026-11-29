"""Independently identify the literal mixed near miss as PG(3,3)."""
from itertools import combinations,product
from pathlib import Path
import witness as w

def norm(x):
    c=next(y for y in x if y)
    return tuple(c*y%3 for y in x)
F=[x for x in product(range(3),repeat=4)if next((y for y in x if y),0)==1]
def pg(a,b):
    u=norm(tuple((x+y)%3 for x,y in zip(a,b)))
    v=norm(tuple((x-y)%3 for x,y in zip(a,b)))
    return frozenset((a,b,u,v))
S=lambda x,y:w.J[tuple(sorted((x,y)))]
through={i:[]for i in w.P}
for r in w.lines:
    for x in r:through[x].append(r)
def span(a,b,c):
    return frozenset().union(*(S(a,x)for x in S(b,c)))

N=set()
for r in w.lines:
    for a in w.P:
        if a in r:continue
        Q=frozenset().union(*(S(a,x)for x in r))
        if all(S(x,y)<=Q for x,y in combinations(sorted(Q),2)):N.add(Q)
assert len(N)==40 and all(sum(set(l)<=P for P in N)==4 for l in w.lines)
old=min((x for x in combinations(w.P,3) if x[0] not in S(x[1],x[2])))
old=(*old,min(set(w.P)-span(*old)))
std=[tuple(int(i==j)for i in range(4))for j in range(4)]
target={pg(a,b)for a,b in combinations(F,2)}
for bits in product(range(2),repeat=6):
    D=dict(zip(old,std))
    for v,(i,j) in zip(bits,combinations(range(4),2)):
        X=sorted(S(old[i],old[j])-{old[i],old[j]})
        Y=sorted(pg(std[i],std[j])-{std[i],std[j]})
        D.update(zip(X,Y if not v else Y[::-1]))
    err=False
    for _ in range(40):
        todo=set(w.P)-set(D)
        if not todo:break
        progress=False
        for a in sorted(todo):
            new=set(F)
            for r in through[a]:
                known=[D[x]for x in r if x in D]
                if len(known)>=2:new&=pg(*known[:2])
            if not new:err=True;break
            if len(new)==1:
                (x,)=new
                if x in D.values():err=True;break
                D[a]=x;progress=True
        if not progress or err:break
    if err or len(D)!=40:continue
    if {frozenset(D[x]for x in l)for l in w.lines}==target:break
else:
    raise AssertionError('No explicit isomorphism found')
assert len(set(D.values()))==40
print('Exact PG(3,3) isomorphism verified, 40 subplanes, every line in 4.')
print('Images by source point:',[D[x]for x in range(40)])
assert all(w.full_orthogonal(w.lines,A)for A in w.selected)
print('All 65 individual auxiliary support tests pass, but the global cap fails.')
