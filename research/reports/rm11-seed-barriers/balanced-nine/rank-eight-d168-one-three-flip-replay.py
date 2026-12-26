from itertools import combinations_with_replacement, product
from math import comb

def H(v):
    w=list(v); d=1
    while d<len(w):
        for a in range(0,len(w),2*d):
            for j in range(a,a+d):
                w[j],w[j+d]=w[j]+w[j+d],w[j]-w[j+d]
        d*=2
    return w

def S(q,x):
    return (-1)**((x&q).bit_count()%2)

def row(extra):
    return H([((8-2*x.bit_count()+sum(z*S(q,x) for q,z in extra)+1)%3)-1
              for x in range(128)])

allowed={4,12,20,36}
assert max(map(abs,row([])))==27
assert min(max(map(abs,row([((1<<k)-1,s)]))) for k in range(2,8) for s in (-1,1))==36
assert {t for t in range(-3,4) if abs(54-6*t) in allowed}=={3}
nrows=0
for X in combinations_with_replacement(range(4),7):
    E=[sum(1<<j for j,x in enumerate(X) if x>>i&1) for i in (0,1)]
    if E[0]==E[1] or any(e.bit_count()<2 for e in E):
        continue
    for signs in product((-1,1),repeat=2):
        nrows+=1
        assert any(all(abs(2*v-6*t) not in allowed for t in (-1,0,1))
                   for v in row(list(zip(E,signs))))
assert nrows==300

def binom(n,k):
    return comb(n,k) if 0<=k<=n else 0

for n,d,begin,end in [(27,11,11520,11648),(25,10,5216,5600)]:
    def K(w):
        return sum((-1)**i*binom(w,i)*binom(n-w,4-i) for i in range(5))
    J=tuple(range(d,n//2+1))
    assert len(J)==3
    cases=[]
    for a in range(256):
        for b in range(256-a):
            c=(a,b,255-a-b)
            if sum(t*(n-2*j)**2 for t,j in zip(c,J))!=256*n-n*n:
                continue
            cases.append(K(0)+K(n)+2*sum(t*K(j) for t,j in zip(c,J)))
    assert cases==list(range(begin,end+1,32))
    assert all(z%512 for z in cases)
print("Eight-/nine-point peaks, 300 ten-point rows and both fourth-moment obstructions passed.")
