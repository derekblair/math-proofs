from math import isqrt, prod

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def v_at_small_modular_power(x,e,s,p):
    q=p**10
    y=(pow(x,e,q)-s)%q
    assert y
    v=0
    while y%p==0:
        v+=1
        y//=p
    return v

def phi5(t):
    return sum(t**k for k in range(5))

assert [phi5(t)%9 for t in range(9)]==[1,5,4,4,8,7,7,2,1]
assert phi5(-1)==1
assert phi5(10)==41*271 and phi5(-8)==11*331
for x,s,p,d in [(10,1,41,5),(8,-1,11,10)]:
    assert prime(p)
    assert pow(x,d,p)==1 and all(pow(x,f,p)!=1 for f in range(1,d))
    vals=[v_at_small_modular_power(x,5*p**k,s,p) for k in range(6)]
    assert vals==list(range(1,7))
    print('LTE:',x,s,p,vals)

L=[7,13,37,73]
A=[next(x for x in range(1,l) if pow(x,2**i,l)==1 and (not i or pow(x,2**(i-1),l)==l-1)) for i,l in enumerate(L)]
M=prod(L)
x=next(x for x in range(2,M+1) if all(x%l==a for l,a in zip(L,A)))
rs=[r for r in range(5,1000) if prime(r) and all(pow(r,(l-1)//3,l) not in [0,1] for l in L) and all((x-1 if not i else pow(x,2**(i-1),r)+1)%r for i in range(len(L)))]
assert A==[1,12,6,10] and (M,x)==(245791,132651) and rs[:4]==[19,59,61,67]
D=set()
for i,l in enumerate(L):
    assert prime(l) and (l-1)%(3*2**i)==0
    for r in rs[:4]:
        for j in range(1,4):
            t=pow(x,r**(j-1),l) if not i else -pow(x,2**(i-1)*r**(j-1),l)
            assert t%l==1 and sum(pow(t,k,l) for k in range(r))%l==r%l
            assert pow(r,(l-1)//3,l) not in [0,1]
            d=2**i*r**j
            assert d not in D
            D.add(d)
assert len(D)==48
print('CRT grid:',x,M,L,A,rs[:4],'distinct certified orders:',len(D))

for n in range(2,501):
    for sign in [-1,1]:
        a=3*n**4+sign*n
        assert a**3 < 27*phi5(sign*n**3) < (a+1)**3
print('SIGNED-CUBIC-BRACKETS-PASS', 998)
