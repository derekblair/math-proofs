def H(v):
    w=list(v); d=1
    while d<len(w):
        for a in range(0,len(w),2*d):
            for j in range(a,a+d):
                w[j],w[j+d]=w[j]+w[j+d],w[j]-w[j+d]
        d*=2
    return w

def basis_row(r,k=0,s=0):
    return H([((r+1-2*x.bit_count()+s*(-1)**((x&((1<<k)-1)).bit_count()%2)+1)%3)-1
              for x in range(1<<r)])

v=basis_row(7)
assert [a for a,z in enumerate(v) if abs(z)==27]==[63,95,111,119,123,125,126,127]
assert all(v[a]==27 for a in range(128) if a.bit_count()>=6)
assert [(127 ^ a).bit_count() for a in range(128) if v[a]==27].count(1)==7
assert max(map(abs,basis_row(6)))==27
expected={(2,1):45,(2,-1):36,(3,1):45,(3,-1):36,(4,1):39,(4,-1):42,
          (5,1):39,(5,-1):42,(6,1):41,(6,-1):40,(7,1):41,(7,-1):40}
assert all(max(map(abs,basis_row(7,k,s)))==v for (k,s),v in expected.items())
assert {j for j in range(-4,5) if abs(54-6*j) in {4,12,20,36}}=={3}
assert {j for j in range(7) if abs(6-2*j) in {2,6}}=={0,2,4,6}
assert 27*2>18+3*6 and 3*64**2>60**2
print("Circuit scalar, signed-basis and quotient checks passed.")
