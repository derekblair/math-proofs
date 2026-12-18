from itertools import product

def H(xs):
    return [sum(v * (-1)**((a & x).bit_count() % 2) for x,v in enumerate(xs))
            for a in range(len(xs))]

def rank(S):
    span={0}
    for v in S:
        span |= {v ^ q for q in span}
    return len(span).bit_length()-1

def polynomial_degree(S):
    W=list(S)
    for i in range((len(W)-1).bit_length()):
        for x in range(len(W)):
            if x>>i&1:
                W[x]^=W[x^(1<<i)]
    return max((u.bit_count() for u,s in enumerate(W) if s),default=0)

for sign in product((-1,1), repeat=4):
    t=H(sign)
    if sign[0]*sign[1]*sign[2]*sign[3]==1:
        assert sorted(map(abs,t))==[0,0,0,4]
    else:
        assert set(map(abs,t))=={2}
        assert polynomial_degree([int(v<0) for v in t])<=2

A=H([((8-2*x.bit_count()+1)%3)-1 for x in range(128)])
E=[a for a,v in enumerate(A) if abs(v)==27]
assert len(E)==8 and rank([x^E[0] for x in E])==7
for S,expected in [((-4,0,4),{(12,-4),(12,0)}),((-2,2),{(12,-2)})]:
    pairs={(b,s) for b in (12,-4,-20,-36) for s in S
           if (b+3*s)%3==0 and abs(b+3*s)<=12}
    assert pairs==expected
assert (64-64//4)//2==24 and 24+32<64
assert sum((9+(1<<i)-1)//(1<<i) for i in range(9))==24>21
print("Signed plane cases, integer peak basis and binary code bound passed.")
