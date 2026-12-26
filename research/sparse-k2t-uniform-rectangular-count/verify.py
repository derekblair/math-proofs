from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

s0=F(707106,500000);s1=F(707107,500000)
assert s0*s0<2<s1*s1
r0=2*s0-2;r1=2*s1-2;c0=r0+F(1,2);c1=r1+F(1,2)
assert F(13,10)<c0<c1<F(1329,1000)
sp=[(64,F(11,20),F(34,100),F(38,100),F(99,100),F(984,1000),F(821,1000)),
    (32,F(3,5),F(35,100),F(425,1000),F(98,100),F(969,1000),F(81,100))]
for t,lam,et,pde,yde,ylo,slope in sp:
    assert F(1,3)*t/(t-1)<et and lam-et/2==pde and 1-et/t>=yde
    assert 1-yde/t>=ylo
    assert r0-pde/t>=F(4,5) and r1<=F(83,100)
    assert 1-F(83,100)**2/(4*ylo*ylo)>=slope
    assert F(7,5)*pde+yde*slope-F(t,t*t-1)>F(1329,1000)
    for v in range(t,3000):
        own=r1-F(1,2) # less than 1/3
        assert own*v/(v-1)<et and 1-yde/v>=ylo
        assert F(7,5)*pde+yde*slope-F(v,v*v-1)>c1
assert c0/(63*64)>F(3,5)/63**2
assert c1/64<F(1,31)
assert c0*32>F(6,5) and c0*64>F(11,10)
print('exact derivative, parity-loss, extrema and injectivity inequalities PASS')

# Standalone check of all five plan identities in a role-separated
# signed instance. Weighted masks, support cancellation, and
# different numbers of leaves on the two paired sides are included.
rng=Random(42881); tests=0; queries=0
for t in range(3,12):
    for _ in range(175):
        nu,nv=rng.randrange(1,5),rng.randrange(1,5)
        sz=[rng.randrange(1,4) for i in range(t)]
        def weights(n):
            return [{(u,z):rng.randrange(-3,4) for u in range(n)
                     for z in range(sz[i]) if rng.randrange(3)} for i in range(t)]
        A=weights(nu);B=weights(nv)
        def w(C,i,u,z):return C[i].get((u,z),0)
        def path(i,u,v):
            return sum(w(A,i,u,z)*w(B,i,v,z) for z in range(sz[i]))
        full=sum(prod(path(i,u,v) for i in range(t))
                 for u in range(nu) for v in range(nv))
        masked={(u,v) for u in range(nu) for v in range(nv)
                if any((u,z) in A[0] and (v,z) in B[0] for z in range(sz[0]))}
        assert full==sum(prod(path(i,u,v) for i in range(t)) for u,v in masked)
        p0=t//2
        check=0
        for leaf in product(*(range(z) for z in sz)):
            low=sum(prod(w(A,i,u,z) for i,z in enumerate(leaf)) for u in range(nu))
            left=[prod(w(B,i,v,leaf[i]) for i in range(p0)) for v in range(nv)]
            right=[prod(w(B,i,v,leaf[i]) for i in range(p0,t)) for v in range(nv)]
            high=sum(a*b for a,b in zip(left,right))
            assert high==sum(prod(w(B,i,v,z) for i,z in enumerate(leaf)) for v in range(nv))
            check+=low*high;queries+=1
        assert check==full
        tests+=1
print(tests,'signed literal scalar controls and',queries,'paired-tuple entries PASS')

def W(*dims):
    a,b,c=sorted(dims,reverse=True)
    if c*(a+b)<=a*b:return a+b
    return (a*b+a*c+b*c)**2/(4*a*b*c)
def corner(t,T):
    b=(T-1)/(t-1); v=2-T; a=v-b; z=2*v-b
    assert 0<=a<=b<=1 and 0<z<1
    assert 1+(t-1)*b==2-z+a==W(1-a,1-b,z)==T
    return W((t//2)*z,1-b,((t+1)//2)*z)
def root(t):
    l=F(19,10); h=F(2) # restrict to close bracket to preserve the shape assertions
    l=2-c1/t;h=2-c0/t+F(11,20)/(t*t)
    assert corner(t,l)>l and corner(t,h)<h
    for j in range(80):
        z=(l+h)/2
        if corner(t,z)>z:l=z
        else:h=z
    return (l+h)/2
for t in [64,65,96,97,128,129,256,257,1024,1025]:
    T=root(t)
    assert 2-c1/t<T<2-c0/t+F(11,20)/t**2
    # Rational square-root enclosures, with uniform asymptotic slack.
    assert (T-2+c0/t)*t*t>F(5,4)*(s0-1)-F(2,t)-F(1,100)
    assert (T-2+c1/t)*t*t<F(5,4)*(s1-1)+F(2,t)+F(1,100)
print('ten exact rational root brackets across even/odd t PASS')
