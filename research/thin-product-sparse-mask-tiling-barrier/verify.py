from itertools import combinations, product
from random import Random

def validate(q):
    V=list(product(range(q),repeat=2))
    shadow=[{j for j,(a,c) in enumerate(V) if (y-a*x-c)%q==0} for x,y in V]
    h=q*q
    assert sum(map(len,shadow))==q**3
    assert all(len(a)==q for a in shadow)
    assert all(sum(j in a for a in shadow)==q for j in range(h))
    assert all(len(a&b)<=1 for a,b in combinations(shadow,2))
    def check(A,B):
        R=max(len(A),len(B))
        e=sum(len(shadow[i]&B) for i in A)
        assert e*e<=R*e+R**3
        assert e<=R+R**1.5
    if q==2:
        S=[{i for i in range(h) if (a>>i)&1} for a in range(1<<h)]
        for A,B in product(S,repeat=2): check(A,B)
        return len(S)**2
    r=Random(q)
    for _ in range(20000):
        A=set(r.sample(range(h),r.randrange(h+1)))
        B=set(r.sample(range(h),r.randrange(h+1)))
        check(A,B)
    return 20000
assert 3*173 < 1000 # .173*(1+.5)<.5, using denominator 2000
print(sum(validate(q) for q in [2,3,5,7]),'exact/seeded finite mask checks')
