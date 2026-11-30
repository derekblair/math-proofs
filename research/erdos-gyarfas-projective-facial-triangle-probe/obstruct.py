from fractions import Fraction
BAD = {4,8,16,32}
def lengths(w):
    d=len(w)
    rim={2+sum(w[(i+j)%d]-2 for j in range(k))
         for i in range(d) for k in range(1,d)}
    cen={d+sum(w[j]-2 for j in range(d) if m>>j&1)
         -2*sum((m>>j&1) and (m>>((j+1)%d)&1) for j in range(d))
         for m in range(1<<d)}
    return rim,cen
for w in [(6,6,6),(6,6,6,6,6),(3,6,5,6,63,6)]:
    r,c=lengths(w)
    assert not BAD&(r|c)
    print(len(w),sorted(r),sorted(c))
# Let x = T_{36}, y = T_{56}, z = T_{6,63}. The necessary upper
# bounds are x <= -1, y <= -1/5, z >= -1. Hence -x-y+z > 0.
assert 1+Fraction(1,5)-1 == Fraction(1,5)
