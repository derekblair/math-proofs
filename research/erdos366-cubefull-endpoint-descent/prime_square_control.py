def val(n,p):
    r=0
    while n%p==0:
        n//=p
        r+=1
    return r
n=0
for p in (3,5,7,11,13,17,19):
    for a in range(2,131):
        v=a**p
        for eps in (-1,1):
            q=a+eps
            assert val(v+eps,p)==(0 if q%p else val(q,p)+1)
            for l in (2,3,5,7,11,13,17,19,23):
                if l!=p and (v+eps)%l==0:
                    assert val(v**p+eps,l)==val(v+eps,l)
                    n+=1
print(n,'literal unchanged-prime comparisons; 1806 prime-square LTE identities')
