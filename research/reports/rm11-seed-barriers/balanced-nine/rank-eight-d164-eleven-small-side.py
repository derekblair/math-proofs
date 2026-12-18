from math import comb

def C(a,b):
    return comb(a,b) if 0<=b<=a else 0
def K(r,w):
    return sum((-1)**i*C(w,i)*C(23-w,r-i) for i in range(r+1))
J=(8,9,10,11)
M=[[K(r,0)+K(r,23),*[2*K(r,j) for j in J]] for r in range(0,24,2)]
out=[];seen=0
for a in range(256):
    for b in range(256-a):
        rhs=256*23-23**2-255-48*a-24*b
        if rhs<0 or rhs%8:
            continue
        c=rhs//8;d=255-a-b-c
        if d<0:
            continue
        v=(a,b,c,d);seen+=1
        if all((q:=z[0]+sum(x*y for x,y in zip(v,z[1:])))>=0 and q%512==0 for z in M):
            out.append(v)
assert seen==3999 and len(out)==26 and min(v[0] for v in out)==33

def chi(x,y):
    return 1-2*((x&y).bit_count()%2)
def H(a):
    a=a[:];d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a

P={12,-4,-20,-36}
A=H([(9-2*x.bit_count())%3-1 for x in range(128)])
assert A==[(-1,3,-9,27)[x.bit_count()//2] for x in range(128)]
for k in [3,5,7,9,11]:
    for y,a in enumerate(A):
        for n in range(k+1):
            T=k-2*n
            for s in [-1,1]:
                if s*(2*a-6*T) in P:
                    assert T%4==3
                    assert s==(-1)**(((n>>1)&1)^((y.bit_count()>>1)&1)^(k in [7,9]))
for X in [(1,2,4,8,15),(1,2,4,120,127)]:
    c=[chi(x,127)*(1 if i<4 else -1) for i,x in enumerate(X)]
    v=[2*A[y]-6*sum(t*chi(x,y) for x,t in zip(X,c)) for y in range(128)]
    assert sum(x not in P and -x not in P for x in v)==4

factor={1:-1,3:1,5:-1,9:-1,13:-1,15:1}
for w in range(2,7):
    for s in [-1,1]:
        B=H([(8-2*x.bit_count()+s*chi(x,(1<<w)-1))%3-1 for x in range(64)])
        if s<0:
            assert any(x%2==0 for x in B)
            continue
        assert all(abs(x) in factor for x in B)
        L=[(1 if x>0 else -1)*factor[abs(x)] for x in B]
        assert any(all(L[y]==u*chi(y,l) for y in range(64)) for l in range(64) for u in [-1,1])
        for v in set(B):
            for n in range(1,10,2):
                T=10-2*n
                for sign in [-1,1]:
                    if sign*(4*v-6*T) in P:
                        assert sign==(1 if v>0 else -1)*factor[abs(v)]*(-1)**((n>>1)&1)
for n in [2,4,6,8]:
    assert (-1)**(1^((n>>1)&1))*(-6*(10-2*n)) in P
print("At least 33 eight-sides, odd-correction phase, five-pair caps, and ten-term affine factor verified.")
