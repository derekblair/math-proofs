from math import comb

n=23
J=(7,9,10,11)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(i,h):
    return sum((-1)**p*C(h,p)*C(n-h,i-p) for p in range(i+1))

raw=[]
for a in range(256):
    for b in range(256-a):
        left=255-a-b
        r=256*n-n*n-81*a-25*b-left
        if r%8==0 and 0<=r//8<=left:
            raw.append((a,b,r//8,left-r//8))
want=[2751,2751,174,45,45,45,45,45,45,45,35,0]
for i,expected in zip(range(0,n+1,2),want):
    raw=[v for v in raw if
         (t:=K(i,0)+K(i,n)+sum(x*(K(i,j)+K(i,n-j)) for x,j in zip(v,J)))>=0
         and t%512==0]
    assert len(raw)==expected
    print(i,len(raw))
assert not raw
