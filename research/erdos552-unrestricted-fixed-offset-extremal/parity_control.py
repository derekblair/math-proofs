for q in (2**t for t in range(2,31)):
    k=q+1
    for u in range(min(50,q//2)):
        n=q*q+q-u
        tau=u+2
        raw=tau*(k-tau)
        rounded=raw+((k*n-raw)&1)
        construction=tau*k-2*(u+1)
        assert (k*n-construction)//2==q*(q+1)**2//2-(u+1)*q
        assert 0<=construction-rounded<=u*u+2*u+2
        if u==1:
            assert rounded==3*k-8 and construction-rounded==4
print('Exact even-q construction and parity budget, 29 arithmetic q values')
