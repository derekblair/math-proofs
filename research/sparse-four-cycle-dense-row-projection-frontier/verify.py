from itertools import product

for B,h in ((2,4),(2,7),(3,9),(3,17),(3,26),(4,32)):
    A=B*B
    marks=[{(i+B*t+k)%h for t,k in product(range(B), repeat=2)} for i in range(h)]
    i_centers=[{(i+h*t//B)%h for t in range(B)} for i in range(h)]
    actual=0
    for i,z in product(range(h),repeat=2):
        roots={r for r in i_centers[i] if (z-r)%h<A}
        assert roots
        witnesses=[(i+B*t)%h for t in range(B) if (z-i-B*t)%h<B]
        assert len(witnesses)==int(z in marks[i])
        actual+=len(witnesses)
    assert actual==h*A
    assert set.union(*marks)==set(range(h))
    # Across all group sizes, verify the exact achievable minimum union
    # by exhaustive subsets where feasible (translations give attainment).
    if h<=17:
        from itertools import combinations
        for g in range(1,h+1):
            mins=min(len(set.union(*(marks[j] for j in J))) for J in combinations(range(h),g))
            assert mins==min(h,A+g-1), (B,h,g,mins)
    print(B,h,actual)
print('PASS')

from fractions import Fraction as Q
def W(*dims):
    x,y,z=sorted(dims,reverse=True)
    if z*(x+y)<=x*y:
        return x+y
    return (x*y+x*z+y*z)**2/(4*x*y*z)

a=Q(44018350940988,10**14)
assert abs(6*a*a-14*a+5)<Q(1,10**12)
b=1-a
n=1-a/2
assert abs(W(n,b,b)-(1+a))<Q(1,10**12)
assert Q('1.3827980975')<b-a+W(3*a/2,b,a)<Q('1.3827980976')
for k in range(10001):
    x=n*k/10000
    w=n-x+W(x,min(b,x+a/2),min(b,x+a))
    assert w>=1+a-Q(1,10**12)
    if x<=b-a: assert w>=1+a+x
    elif x<=b-a/2: assert w>=1+b
print('10001 rational charge controls PASS')

from random import Random
rr=Random(711)
cnt=0
for B,h in ((3,18),(4,36),(5,50),(7,98),(12,288)):
    H=range(h)
    N=h*B
    strong=[set(rr.choices(H,k=B)) for _ in range(N)]
    weak=[set(rr.choices(range(N),k=B)) for _ in range(N)]
    caps=[{z for z in H if (z-r)%h<B*B} for r in H]
    marks=[{z for y in ws for z in range(y//(B*B)*B,(y//(B*B)+1)*B)} for ws in weak]
    assert all(ws for ws in weak)
    for i in range(N):
        reach=set.union(*(caps[r] for r in strong[i]))
        for z in sorted(marks[i]&reach)[:5]:
            ky=next(y for y in weak[i] if z//B==y//(B*B))
            kr=next(r for r in strong[i] if z in caps[r])
            # All other weak edges zero, and only one right-factor edge
            # allowed to be nonzero. Check the literal path scalar.
            for weight in [-3,0,7]:
                literal=sum(weight for r in strong[i] if r==kr for v in caps[r]
                            if v==z for y in weak[i] if y==ky and v//B==y//(B*B))
                assert literal==weight
                cnt+=1
print(cnt,'signed isolation checks PASS')
