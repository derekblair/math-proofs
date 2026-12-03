from math import comb

def chi(x,y):
    return 1-2*((x&y).bit_count()%2)

def H(a):
    a=a[:];d=1
    while d<len(a):
        for j in range(len(a)):
            if not j&d:
                a[j],a[j|d]=a[j]+a[j|d],a[j]-a[j|d]
        d*=2
    return a

def center(s):
    return (s+1)%3-1

palette={12,-4,-20,-36}
factor={1:-1,3:1,5:-1,9:-1,13:-1,15:1}
for size in range(2,7):
    extra=(1<<size)-1
    for s in [-1,1]:
        B=H([center(7-2*x.bit_count()+s*chi(x,extra)) for x in range(64)])
        if s<0:
            assert any(x%2==0 for x in B)
            continue
        assert all(abs(x) in factor for x in B)
        base=[(1 if x>0 else -1)*factor[abs(x)] for x in B]
        assert any(all(base[y]==u*chi(y,l) for y in range(64))
                   for l in range(64) for u in [-1,1])
        for b in set(B):
            for n in range(0,9,2):
                w=4*b-6*(8-2*n)
                for sig in [-1,1]:
                    if sig*w in palette:
                        assert sig==(1 if b>0 else -1)*factor[abs(b)]*(-1)**((n>>1)&1)
for n in range(1,8,2):
    assert (-1)**((n>>1)&1)*(-6*(8-2*n)) in palette
print("Rank-six integer rows, affine baselines, and signed palette verified.")

def C(a,b):
    return comb(a,b) if 0<=b<=a else 0
def K(r,w):
    return sum((-1)**i*C(w,i)*C(23-w,r-i) for i in range(r+1))
J=(9,10,11)
seen=0
for exception in range(9):
    rest=255-int(exception!=0)
    for a in range(rest+1):
        for b in range(rest-a+1):
            v=(a,b,rest-a-b)
            if sum(x*(23-2*j)**2 for x,j in zip(v,J))+bool(exception)*(23-2*exception)**2!=256*23-23**2:
                continue
            seen+=1
            vals=[K(r,0)+K(r,23)+2*bool(exception)*K(r,exception)
                  +2*sum(x*K(r,j) for x,j in zip(v,J)) for r in range(0,24,2)]
            assert any(x<0 or x%512 for x in vals)
assert seen==224
print("All 224 affine-code moment candidates with an optional small direction fail.")
