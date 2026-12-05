from itertools import product
for p,q in [(3,4),(3,5),(4,5),(4,3),(5,3),(5,4)]:
    d=2*p*q
    w=[i*q+j*p for i,j in product(range(p+1),range(q+1))]
    assert w.count(d)==1 and max(x for x in w if x<d)==d-min(p,q)
    collisions={i for i in w if w.count(i)>1}
    assert collisions=={p*q} and w.count(p*q)==2
print("PASS top-only classification and exact second-highest gap in six orientations")
