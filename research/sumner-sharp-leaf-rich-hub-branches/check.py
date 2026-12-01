checks=0
for s in range(1,81):
    for row,lam,K,R in [(0,2,s,2*s-1),(1,2,max(s,2*s-2),2*s-1),(2,3,max(s,3*s-3),2*s)]:
        assert R>=(lam-1)*s
        for u in range(1,2 if row==0 else s+1):
            assert K-s+u>=max(1,lam*(u-1))
        D=max(2,s+K-1)
        for d in range(D,D+9):
            for r in (R,R+1,R+6):
                for delta in range(1,2*s+1):
                    h=2*d-delta
                    l=2*r-1+delta
                    g=max(K,d+2*s-r-delta+1)
                    assert h>0 and g<=h
                    assert g+(l-r-s)>=d+s
                    if delta==1: assert l>=2*r
                    else:
                        cost=h-g+1
                        assert 2*cost>=h
                        assert l-(h*(delta-1)//2)//cost>=2*r
                    checks+=1
print(f'PASS optimal host score inequalities for {checks} normalized integer profiles')
