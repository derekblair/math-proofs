from weighted import checked, forbidden

assert [k for k in range(5) if not forbidden(4,k)] == [1]
assert [k for k in range(4) if not forbidden(3,k)] == [0,2]
for d in (4,8,16,32):
    for k in range(d+1):
        if 2*k>=d:
            assert d+k<=2*d<=d+2*k
# Three possible local membership counts at a marked vertex.
assert [(r, r-r*(r-1)//2) for r in range(1,4)] == [(1,1),(2,1),(3,0)]
# A shadow triangle around two contracted vertices genuinely reaches
# the bounded-price barrier: all three adjacent pairs may be high.
d,k=3,2
assert checked(d,(0,1,1),[(63,2)]*3,(0,0,0))
print('weighted core intervals and radius-one control pass')
