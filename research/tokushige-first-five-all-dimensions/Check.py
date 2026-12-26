from math import comb
from itertools import product

def parts(n):
    return [(i,j,n-i-j,comb(n,i)*comb(n-i,j)) for i in range(n+1) for j in range(n+1-i)]

expected={
 1:(3,(0,0,0,0),3),
 4:(36,(3,0,0,0),33),
 7:(630,(177,21,3,0),429),
 10:(12600,(5139,1440,198,27),5796),
 13:(270270,(134037,52389,12789,2001),69054),
 16:(6054048,(3400449,1600524,531624,122124),399327),
}
for n,(size0,bad0,margin0) in expected.items():
    k=(n-1)//3
    a1=3*comb(n,k+1)*comb(n-k-1,k)
    maxima=[0]*4
    for m in parts(n):
        bad=[0]*4
        checked=0
        for X in product(*(parts(s) for s in m[:3])):
            first=[sum(t[i] for t in X) for i in range(3)]
            if sorted(first)!=[k,k,k+1]: continue
            second=[sum(X[b][(a+b)%3] for b in range(3)) for a in range(3)]
            ways=X[0][3]*X[1][3]*X[2][3]
            checked+=ways
            for r in range(2,6):
                if min(second)<k+1-r or max(second)>k+r: bad[r-2]+=ways
        assert checked==a1
        maxima=[max(x,y) for x,y in zip(maxima,bad)]
    margin=a1-sum(maxima)
    assert margin>0 and (a1,tuple(maxima),margin)==(size0,bad0,margin0)
    print('residual',n,'first',a1,'row-wise-max-fail',*maxima,'positive-margin',margin)

for lo,hi in [(-4,5),(-3,4)]:
    states={(i,j,1-i-j) for i in range(lo,hi+1) for j in range(lo,hi+1) if lo<=1-i-j<=hi}
    count=0
    for n in (3,6):
        for h in parts(n):
            x=tuple(v-n//3 for v in h[:3])
            for s in states:
                assert any(tuple(s[i]+x[(i+r)%3] for i in range(3)) in states for r in range(3))
                count+=1
    print('rotation closure',lo,hi,len(states),count)
