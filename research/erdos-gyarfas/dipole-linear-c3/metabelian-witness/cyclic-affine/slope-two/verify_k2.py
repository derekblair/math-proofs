from collections import Counter, defaultdict
from itertools import combinations

FAR="01020210212010210202120120202012"
NEAR="10101201210102102012102101020120"
AB="0101012010201212"

def clean(D):return tuple(sorted((a,b,c) for (a,b),c in D.items() if c))
def trace(w):
    e=0;s=0;trail=[];ret=[(0,0,0,())]
    for i,q in enumerate(map(int,w)):
        h=1 if i%2==0 else -1
        e0=e;e+=h*q
        if q==2:
            trail.append((min(e,e0),h))
            s+=h
        z=0;D=Counter()
        for t,c in reversed(trail):
            D[t,z-(c<0)]+=c
            z+=c
        ret.append((1-i%2,e,s,clean(D)))
    return ret
def profile(w):
    st=trace(w)
    assert st[-1]==st[0] and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    z=set();m=defaultdict(set);span=0
    for a,b in combinations(st[:-1],2):
        u,e,j,p=a;v,f,k,q=b
        if u!=v:continue
        span=max(span,abs(f-e))
        if e!=f:continue
        if j>k:j,k,p,q=k,j,q,p
        d=Counter({(a,b):c for a,b,c in p})
        d.subtract({(a,b):c for a,b,c in q})
        C=clean(d)
        if j==k:
            assert C
            h=min(t for _,t,_ in C)
            s=C[0][2]
            assert abs(s)==1
            z.add(tuple((a,t-h,s*c) for a,t,c in C))
        else:
            m[k-j].add(tuple((a,t-j,c) for a,t,c in C))
    l=min(a for c in z for a,_,_ in c)
    return {tuple((a-l,t,c) for a,t,c in r) for r in z},{j:len(v) for j,v in m.items()},span
def expected(gap,power):
    return {((0,0,1),(1,0,-1)),((gap,0,1),(gap+1,0,-1)),
            ((0,power,1),(1,power,-1),(gap,0,-1),(gap+1,0,1)),
            ((0,power,1),(1,power,-1),(gap,0,1),(gap+1,0,-1))}
assert profile(FAR)==(expected(4,2),{},6)
assert profile(NEAR)==(expected(2,0),{1:8},4)
p=trace(AB);assert p[-1][:3]==(0,0,0)
assert p[-1][3]==((-3,-1,1),(0,-2,1),(0,-1,-1),(1,-2,-1))
assert len(set(x[:3] for x in p[:-1]))==16
assert max(abs(x[1]-y[1]) for x,y in combinations(p[:-1],2) if x[0]==y[0])==5
assert max(x[2] for x in p)-min(x[2] for x in p)==2
assert {abs(u[2]-v[2]) for u,v in combinations(p[:-1],2) if u[:2]==v[:2]}=={1}
for w in ("2101",):
    p=trace(w)
    assert p[-1]==(0,0,1,((0,0,1),))
    assert len(set(x[:2] for x in p[:-1]))==4
print("k2: distant profile 4/0 span6; near profile 4/8 span4; equal-lamp repair and base C4 PASS")
