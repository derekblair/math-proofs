"""Exact unit-containing rank-three optimum for the prescribed Q9 star."""
from itertools import product,combinations
def sgn(n):return -1 if n%2 else 1
def canonical(v,j):return sgn((v&((1<<j)-1)).bit_count())

V=(15,51)
orbit=(0,V[0],V[1],V[0]^V[1])
rp=[min(v^a for a in orbit) for v in range(128)]
def coeff(x):
    r=rp[x];mask=orbit.index(r^x);sign=1
    for a,i in enumerate(V):
        if mask>>a&1:
            sign*=sgn(sum((i&((1<<j)-1)).bit_count() for j in range(7) if r>>j&1))
            r^=i
    assert r==x
    return sign
phase=[coeff(x) for x in range(128)]
L=sorted({x for x in rp if x.bit_count()%2==0})
R=sorted({x for x in rp if x.bit_count()%2==1})
M=[[0]*16 for _ in range(16)]
for a,x in enumerate(L):
    for j in range(7):
        y=x^(1<<j);b=R.index(rp[y])
        assert M[a][b]==0
        M[a][b]=canonical(x,j)*phase[y]
assert all(sum(a*b for a,b in zip(M[i],M[j]))==(7 if i==j else 0)
           for i in range(16) for j in range(16))
assert all(w*w+28*w-28>0 for w in range(1,17))
assert all(4*x<=x*x+3 for x in range(1,8,2))
s=[-1]*16
f=[-sum(M[i][j] for i in range(16)) for j in range(16)]
last=0; witness=None
for i in range(65536):
    gray=i^(i>>1)
    if i:
        k=(gray^last).bit_length()-1;s[k]=-s[k]
        for j in range(16):f[j]+=2*s[k]*M[k][j]
    assert sum(map(abs,f))<=40
    if sum(map(abs,f))==40:
        witness=(s[:],[1 if x>=0 else -1 for x in f]);break
    last=gray
assert witness is not None
g=dict(zip(L+R,witness[0]+witness[1]))
F=[g[rp[x]]*phase[x] for x in range(128)]
sig={}
for x in range(512):
    for j in range(9):
        if j==8:sig[x,j]=-1
        else:
            a=x&127;b=a^((1<<j)&127)
            sig[x,j]=canonical(x,j)*F[a]*F[b]
        # No holes: upper leaf layer has the same sign as lower.
positive=sum(sig[x,j]>0 for x in range(512) for j in range(9) if not x>>j&1)
faces=0
for x in range(512):
    for j in range(9):
        assert sig[x,j]==sig[x^(1<<j),j]
        for k in range(j+1,9):
            if (x>>j&1) or (x>>k&1):continue
            a,b,c,d=sig[x,j],sig[x,k],sig[x^(1<<j),k],sig[x^(1<<k),j]
            assert min(a,b,c,d)<0 and a*b*c*d==(1 if k==8 else -1)
            faces+=1
periods=[a for a in range(256) if all(v==sig[x^a,j] for (x,j),v in sig.items())]
assert periods==sorted(orbit+tuple(x^128 for x in orbit))
assert positive==1344 and faces==4608
print('bilinear score 40 at binary left index',i,'positive Q9 edges',positive,
      'faces',faces,'exact period group',periods)
print('L/R signs',*witness)
