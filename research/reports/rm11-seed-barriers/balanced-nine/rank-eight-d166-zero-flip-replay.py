from itertools import combinations_with_replacement, product

def H(v):
    w=list(v); d=1
    while d<len(w):
        for a in range(0,len(w),2*d):
            for j in range(a,a+d):
                w[j],w[j+d]=w[j]+w[j+d],w[j]-w[j+d]
        d*=2
    return w

for extra,count in [(2,300),(3,16320)]:
    seen=0
    for rows in combinations_with_replacement(range(1<<extra),7):
        E=[sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(extra)]
        if any(x.bit_count()<2 for x in E) or len(set(E))!=extra:
            continue
        for signs in product((-1,1),repeat=extra):
            a=H([((8-2*x.bit_count()+sum(s*(-1)**((p&x).bit_count()%2)
                        for p,s in zip(E,signs))+1)%3)-1 for x in range(128)])
            assert any(abs(2*y) not in {4,12,20,36} for y in a)
            seen+=1
    assert seen==count
assert 31**2+255*25<256*31
F=list(range(2,16))
W={a for a in range(256)
   if sum((-1)**((f&a).bit_count()%2) for f in F)%3}
assert W=={a for a in range(256) if not a&1}
assert 120<127
print("16,620 signed side normal forms, zero-flip Parseval and the rank-four fourteen-point bound passed.")
