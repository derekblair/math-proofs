from itertools import combinations,product

E=list(combinations(range(5),2))
C={tuple(sorted((i,(i+1)%5))) for i in range(5)}
initial=tuple(1 if e in C else 2 for e in E)

def basis(h):
    S={0}
    for (a,b),c in zip(E,h):
        u=((c<<(2*a))^(c<<(2*b)))&255
        S|={p^u for p in S}
    return len(S)
assert basis(initial)==256
for k in range(1024):
    h=list(initial)
    for j in range(10):
        if k>>j&1:
            old=h[j]
            for c in (1,2,3):
                if c==old:continue
                h[j]=c
                if basis(h)==256:break
            else:raise AssertionError((k,j,h))
    assert basis(h)==256
    assert sum((a!=b)<<i for i,(a,b) in enumerate(zip(h,initial)))==k
print('all 1024 imposed independent K5 pendant inequality patterns lifted with rank eight')

def direct(leaf_type,h,pin):
    G=((0,2),(1,1),(1,2),(2,1))[leaf_type]
    return min(sum(abs(a-b) for a,b in zip((pin,)+p,p+(z,)))
                +sum(p)+G[z] for p in product((0,1),repeat=h) for z in (0,1))
for t,h,s in product(range(4),range(9),(0,1)):
    q=direct(t,h,s)
    if t!=3:assert q==direct(t,min(1,h),s)
    else:assert q==(2 if s==0 else min(3,h+1))
    if t==0:assert q==direct(t,0,s)==s
print('72 literal pinned pendant calculations match all tightened replacements')

for a,h in product((1,2,3),range(1,9)):
    stems={a}
    for _ in range(h):stems={c for s in stems for c in (1,2,3) if c!=s}
    assert {v for c in stems for v in range(4) if v!=c}==set(range(4))
    assert {v for c in stems for v in (1,2,3) if v!=c}=={1,2,3}
print('positive rare limbs: rare-major full, literal all nonzero, at each branch hue')
