#!/usr/bin/env python3
"""Exact denominator-free generator/projective/weighted-lattice controls."""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,isqrt
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

def tn(A):return (1,(1+A)//4) if A%4==3 else (0,A)
def mul(a,b,A):
    t,n=tn(A);x,y=a;u,v=b
    return x*u-n*y*v,x*v+y*u+t*y*v
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,s):return tuple(x*s for x in a)
def cj(a,A):return a[0]+tn(A)[0]*a[1],-a[1]
def Q(a,A):return mul(a,cj(a,A),A)[0]
def div(a,b,A):return scale(mul(a,cj(b,A),A),F(1,Q(b,A)))
def pw(a,n,A):
    r=(1,0)
    for _ in range(n):r=mul(r,a,A)
    return r
def dt(a,b):return a[0]*b[1]-a[1]*b[0]
def val(n,p):
    q=F(n);assert q!=0
    def v(z):
        count=0
        while z%p==0:z//=p;count+=1
        return count
    return v(q.numerator)-v(q.denominator)
def mod(x,p):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,p)%p
def H(vs):
    vs=[tuple(F(x)for x in v)for v in vs]
    d=lcm(*(x.denominator for a in vs for x in a))
    m=hermite_normal_form(Matrix([[int(d*v[i])for v in vs]for i in (0,1)]))
    return tuple(tuple(F(int(m[j,i]),d)for j in (0,1))for i in (0,1))
def ideal_mul(B,C,A):return H(mul(b,c,A)for b,c in product(B,C))
def primes(A,p):
    t,n=tn(A);roots=[r for r in range(p)if (r*r-t*r+n)%p==0]
    return [H([(p,0),(-r,1)]) for r in roots]if roots else [H([(p,0),(0,p)])]
def pick(B,A,p):
    N=abs(dt(*B))
    # This formula is basis invariant, so deliberately test non-Hermite bases.
    for i,b in enumerate((*B,add(*B))):
        if val(Q(b,A),p)==val(N,p):
            J=tuple(div(a,b,A)for a in B)
            assert all(F(x).denominator%p for v in J for x in v)
            assert val(dt(*J),p)==0
            return i,b,J
    raise AssertionError((B,A,p))
def sat(B,L,p):
    a,b=B;u,v=L(a)%p,L(b)%p
    if gcd(u,p)!=1:a,b,u,v=b,a,v,u
    assert gcd(u,p)==1
    return scale(a,p),add(b,scale(a,-(v*pow(u,-1,p)%p)))
def coord(B,z):return (F(dt(z,B[1]),dt(*B)),F(dt(B[0],z),dt(*B)))
def dot(a,b,A):return F(Q(add(a,b),A)-Q(a,A)-Q(b,A),2)
def gauss(B,A):
    a,b=B
    while True:
        if Q(a,A)>Q(b,A):a,b=b,a
        k=(2*dot(a,b,A)+Q(a,A))//(2*Q(a,A))
        if not k:return a,b
        c=add(b,scale(a,-k))
        if Q(c,A)>=Q(a,A):return a,c
        b=c
def local_condition(B,Z,R,A,e,p,h):
    i,b,J=pick(B,A,p)
    K=mul(R,pw(b,e,A),A);V=div(Z,b,A)
    assert val(Q(K,A),p)==val(Q(V,A),p)==0
    assert all(F(x).denominator%p for x in (*K,*V))
    chart=0 if mod(V[1],p) else 1
    xx,qq=V if chart==0 else V[::-1]
    x=F(xx,qq)
    def chart_z(c,y):return (y,1) if c==0 else (1,y)
    def F0(c,y):return mul(K,pw(chart_z(c,y),e,A),A)[1]
    def F1(c,y):return mul(K,mul(pw(chart_z(c,y),e-1,A),(e,0)if c==0 else(0,e),A),A)[1]
    v=val(e,p)
    assert mod(F0(chart,x),p**h)==0
    assert val(F1(chart,x),p)==v
    # Build the classes from coarse roots and divided Taylor digits; then
    # independently compare every normalized root at the full precision.
    small=min(h,2*v+1)
    m=p**(h-v)if h>2*v+1 else p**h
    cls=set()
    for c,t in product((0,1),range(p**small)):
        if c==1 and t%p:continue
        if not mod(Q(chart_z(c,t),A),p) or mod(F0(c,t),p**small):continue
        if h>small:
            for b0 in range(v+1,h-v):
                P=p**(b0+v);t0=mod(F0(c,t),P*p)
                assert t0%P==0
                j=mod(F1(c,t),p**(v+1))
                assert j%p**v==0 and j!=0
                digit=-(t0//P)*pow(j//p**v,-1,p)%p
                t+=digit*p**b0
        cls.add((c,t%m))
    count=0
    for c,r in product((0,1),range(p**h)):
        if c==1 and r%p:continue
        if not mod(Q(chart_z(c,r),A),p):continue
        test=mod(F0(c,r),p**h)==0
        assert test==((c,r%m)in cls)
        if test:
            assert val(F1(c,r),p)==v
            count+=1
    r=mod(x,m)
    assert (chart,r) in cls
    # Integer primitive coefficient linear form in the original B basis.
    L=tuple(mod(j[chart]-r*j[1-chart],m)for j in J)
    assert gcd(gcd(*L),m)==1
    zz=coord(B,Z)
    assert all(c==int(c)for c in zz)
    assert sum(a*int(b)for a,b in zip(L,zz))%m==0
    return L,m,count,(v>0 and h>2*v+1)
def run():
    generators=[0,0,0];types=[0,0,0]
    fields=[1,2,3,5,6,7,11,15,19,23,31,47,71]
    qset=[2,3,5,7,11]
    O=H([(1,0),(0,1)])
    for A,p in product(fields,qset):
        pp=primes(A,p)
        typeid=0 if len(pp)==2 else (1 if abs(dt(*pp[0]))==p else 2)
        for B in (O,*pp,*(ideal_mul(C,C,A)for C in pp),
                  *(ideal_mul(C,E,A)for C,E in product(pp,primes(A,3)))):
            a,b=B
            for C in (B,(b,a),(a,add(a,b)),(b,add(a,b))):
                i,g,J=pick(C,A,p);generators[i]+=1;types[typeid]+=1
                for u,v in product(range(3),repeat=2):
                    z=add(scale(C[0],u),scale(C[1],v))
                    if z==(0,0):continue
                    assert val(Q(z,A),p)-val(abs(dt(*C)),p)==val(Q(div(z,g,A),A),p)
    assert pick(((0,1),(1,-1)),7,2)[0]==2
    # q^e B-coordinate test row starts with z chosen as a generator locally
    # at both selected p. A rational scale forces (R)B^e integral globally.
    both=half=third=allrows=allroots=high=0
    for A,e in product(fields,[2,3,4,5]):
        p,q=2,3
        for B0 in (O,*primes(A,p),*primes(A,q)):
            for Ba in [B0,((0,1),(1,-1))if B0==O else B0[::-1]]:
                N=abs(dt(*Ba))
                c=next(add(scale(Ba[0],a),scale(Ba[1],b))
                    for a,b in product(range(6),repeat=2)if a or b
                    if all(val(Q(add(scale(Ba[0],a),scale(Ba[1],b)),A),r)==val(N,r)for r in (p,q)))
                ca=Q(c,A)//N
                assert all(ca%r for r in (p,q))
                d=324 if e%2 else 288
                sigma=(-1,2)if tn(A)[0] else(0,1)
                w=scale(add((1,0),scale(sigma,d)),ca**e)
                R=div(w,pw(c,e,A),A)
                if tn(A)[0]:half+=1
                if any(pick(Ba,A,r)[0]==2 for r in (p,q)):third+=1
                Lat=((1,0),(0,1));det_expected=1
                for r in (p,q):
                    h=val(w[1],r)
                    L,m,sol,lifted=local_condition(Ba,c,R,A,e,r,h)
                    Lat=sat(Lat,lambda z:L[0]*z[0]+L[1]*z[1],m)
                    det_expected*=m;allrows+=1;allroots+=sol;high+=lifted
                assert abs(dt(*Lat))==det_expected
                cc=coord(Lat,coord(Ba,c));assert all(x==int(x)for x in cc)
                WW=tuple(add(scale(Ba[0],u),scale(Ba[1],v))for u,v in Lat)
                short,long=gauss(WW,A)
                assert abs(dt(short,long))==N*det_expected
                # Physical determinant is sqrt(discriminant)*coefficient det/2.
                disc=A if tn(A)[0] else 4*A
                assert 3*Q(short,A)**2<=disc*dt(short,long)**2
                _,j=coord((short,long),c)
                assert j==int(j)
                assert j*j*disc*dt(short,long)**2<=4*Q(short,A)*Q(c,A)
                both+=1
    print('local generator choices by basis direction',generators,
          '; split/ramified/inert',types)
    print(both,'joined CRT/weighted rows;',half,'half-basis;',third,'third-choice rows;',
          allrows,'local prime rows;',allroots,'literal normalized roots;',high,'singular high lifts')
    # Independent HNF closure enumeration versus the norm-factor streamer.
    def ideal_stream(A,n):
        f={};N=n;pp=2
        while pp*pp<=N:
            while N%pp==0:N//=pp;f[pp]=f.get(pp,0)+1
            pp+=1
        if N>1:f[N]=f.get(N,0)+1
        S={O}
        for p,h in f.items():
            P=primes(A,p)
            def IP(B,k):
                C=O
                for _ in range(k):C=ideal_mul(C,B,A)
                return C
            if len(P)==1:
                d=1 if abs(dt(*P[0]))==p else 2
                parts=[IP(P[0],h//d)] if h%d==0 else []
            else:
                parts=[ideal_mul(IP(P[0],j),IP(P[1],h-j),A)for j in range(h+1)]
            S={ideal_mul(I,J,A)for I,J in product(S,parts)}
        return S
    caps=hnfs=ideals=0
    for A,n in product(fields,range(1,51)):
        expected=set()
        for a in range(1,n+1):
            if n%a:continue
            for b in range(a):
                B=((a,0),(b,n//a));hnfs+=1
                if all(x==int(x)for q in B for x in coord(B,mul(q,(0,1),A))):
                    expected.add(B)
        found=ideal_stream(A,n)
        assert found==expected,(A,n,found,expected)
        ideals+=len(found);caps+=1
    print(caps,'norm/field cases;',hnfs,'HNF candidates;',ideals,'matching ideals')
    # Exhaustive rational LP vertices, independently of the greedy derivation.
    from itertools import combinations
    def deth(A):
        a,b,c=A
        return (a[0]*(b[1]*c[2]-b[2]*c[1])
                -a[1]*(b[0]*c[2]-b[2]*c[0])
                +a[2]*(b[0]*c[1]-b[1]*c[0]))
    def opt(delta):
        ans=F(0)
        for e,upper in product([3,4,5],range(2)):
            i,j=[x for x in [3,4,5]if x!=e]
            C=[((-1,0,0),0),((0,-1,0),0),((0,0,-1),0),((-1,1,0),0),
                ((-1,0,1),0),((e,i,j),1)]
            C.append((((-1)**upper,0,0),(-1)**upper*delta/2))
            for eq in combinations(C,3):
                AA,BB=zip(*eq)
                D=deth(AA)
                if not D:continue
                z=tuple(F(deth([list(a[:c])+[b]+list(a[c+1:])for a,b in eq]),D)for c in range(3))
                if any(sum(a*x for a,x in zip(aa,z))>b for aa,b in C):continue
                l,u,v=z
                ans=max(ans,u+v+min(l,l/2+delta/4))
        return ans
    ds={F(i,97)for i in range(98)}|{F(2,7),F(2,3)}
    for d in sorted(ds):
        target= F(3,14)+d/4 if d<F(2,7) else min(F(1,3),F(1,4)+d/8)
        assert opt(d)==target,(d,opt(d),target)
    print(len(ds),'independent exact LP vertex replays')
if __name__=='__main__':run()
