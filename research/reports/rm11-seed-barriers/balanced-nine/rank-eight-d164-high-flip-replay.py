from math import comb
def C(a,b):
    return comb(a,b) if 0<=b<=a else 0
def K(n,r,w):
    return sum((-1)**i*C(w,i)*C(n-w,r-i) for i in range(r+1))
for n,L,expected in [(17,6,48),(15,5,58)]:
    J=range(L,n//2+1)
    M=[[K(n,r,0)+K(n,r,n),*[2*K(n,r,j) for j in J]] for r in range(0,n+1,2)]
    seen=0
    for a in range(256):
        for b in range(256-a):
            v=(a,b,255-a-b)
            if sum(x*(n-2*j)**2 for x,j in zip(v,J))!=256*n-n*n:
                continue
            seen+=1
            assert any((z:=p[0]+sum(x*y for x,y in zip(v,p[1:])))<0 or z%512 for p in M)
    assert seen==expected

def H(a):
    a=a[:];d=1
    while d<len(a):
        for j in range(len(a)):
            if not j&d:
                a[j],a[j|d]=a[j]+a[j|d],a[j]-a[j|d]
        d*=2
    return a
def center(x):return (x+1)%3-1
def basis(r):
    return H([center(r+1-2*x.bit_count()) for x in range(1<<r)])
def extra(r,w,s):
    return H([center(r+1-2*x.bit_count()+s*(-1)**((x&((1<<w)-1)).bit_count()%2))
              for x in range(1<<r)])
assert all(max(map(abs,extra(3,w,s)))>=4 for w in [2,3] for s in [-1,1])
assert list(map(abs,basis(1)))==[1,1] and max(map(abs,basis(2)))==3
assert extra(2,2,1)==[1]*4 and set(map(abs,extra(2,2,-1)))=={2}
assert sum(abs(x)==3 for x in basis(3))==4

palette={12,-4,-20,-36}
for n in range(0,19,2):
    T=18-2*n; sig=(-1)**(1^((n>>1)&1))
    assert sig*T=={2:-2,6:6,10:-10,14:14,18:-18}[abs(T)]
    assert max(abs(A) for A in range(-128,129) if sig*(2*A-6*T) in palette)==(24 if abs(T)<=6 else 72 if abs(T)==18 else 48)
for a18 in range(129):
    for a14 in range(129-a18):
        for a10 in range(129-a18-a14):
            a6=4*18-16-3*a10-6*a14-10*a18
            a2=128-a18-a14-a10-a6
            if min(a2,a6)<0:
                continue
            b=12-2*(a10+a14)-6*a18
            assert -2*a2+6*a6-10*a10+14*a14-18*a18==16*b
            if b>=4:
                assert a18<=1 and a10+a14+3*a18<=4
print("Two short-code obstructions, small basis peaks, and the 18-term identity verified.")
