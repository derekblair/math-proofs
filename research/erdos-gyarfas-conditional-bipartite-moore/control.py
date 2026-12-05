from fractions import Fraction

Q=1<<16

def power_lower(a,e):
    if not 0<=a<=e: raise ValueError((a,e))
    target=Q**e << a
    lo,hi=Q,2*Q+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**e<=target:lo=mid
        else:hi=mid
    assert lo**e<=target<(lo+1)**e
    return Fraction(lo,Q)

def moore_body(x,y):
    return 1+x+x*y+x*x*y+x*x*y*y

for m in range(17,28):
    p0,q0=m-2,m-6
    e0=3*q0
    total=hoory=moment=0
    remaining=[]
    for p in range(1,p0+1):
        for q in range(1,q0+1):
            lower=max(2*p,2*q,e0-(p0-p)-(q0-q))
            upper=min(3*p,3*q,e0)
            for e in range(lower,upper+1):
                total+=1
                x=power_lower(3*(e-2*p),e)
                y=power_lower(3*(e-2*q),e)
                if q < moore_body(x,y) or p < moore_body(y,x):
                    hoory+=1
                    continue
                if e==3*q:
                    h=e-2*p
                    if q < 8+Fraction(21*h,q):
                        moment+=1
                        continue
                remaining.append((p,q,e))
    assert total==42
    if m<=26:assert not remaining
    else:assert remaining==[(24,21,62),(25,21,63)]
    print(m, 'core triples',total, 'Hoory',hoory, 'semiregular moment',moment,'remaining',remaining)

# At m=27, one residual candidate has a single degree-two minus.
p,q,e=24,21,62
h=e-2*p
S=e+3*h
# For k_*=0,1,2 high plus neighbors of the exceptional minus:
W=min(338-6*k+k*(k-1) for k in range(3))
assert S==104 and W>=328
assert 1+Fraction(3*S+3*W-4-16,e)>q
print("m27 one deficient minus: direct nonreturn lower",1+Fraction(3*S+3*W-20,e),">",q)
# On the semiregular boundary, equality needs the minimal W and all rooted
# endpoint counts saturated. Since sum high-neighbor incidences is 39,
# at least one right vertex has exactly one high neighbor.
p,q,e=25,21,63; h=e-2*p
assert 8+Fraction(21*h,q)==q and 2*q-3*h==3
assert 1+(3+1)+6+4+4==19<q
print("m27 semiregular equality contradiction: three k=1 roots, each at most 19 endpoints")
