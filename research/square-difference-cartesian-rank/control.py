from fractions import Fraction as F
from itertools import product

P=(19,23)
S=[(10,6),(14,6),(2,6),(10,19),(0,16),(0,19),(11,16),(0,20),(11,19),
   (11,20),(10,9),(16,10),(16,19),(10,22),(17,10),(16,22),(17,19),(14,9),
   (17,22),(14,22),(2,9),(2,22),(16,12),(0,5),(1,12),(11,5),(17,12)]
path=[0,1,2,5,9,11,16,17,21,23,25]
inner=[0,1,2,5,7,9,11,12,16,17,19,21,23,25]
Q=[{i*i%p for i in range(p)} for p in P]
def sq(i,j,k): return (S[j][k]-S[i][k])%P[k] in Q[k]
def valid(u,v):
    return u!=v and all(next((sq(i,j,k) for i,j in zip(u,v) if S[i][k]!=S[j][k]),True) for k in range(2))
def height(e):
    words=list(product(range(len(S)),repeat=e))
    h=[1]*len(words)
    for j,v in enumerate(words):
        for i,u in enumerate(words[:j]):
            if valid(u,v):
                h[j]=max(h[j],h[i]+1)
            assert not valid(v,u)
    return max(h)
for R in (path,inner):
    assert len(set(R))==len(R)
    assert all(valid((i,),(j,)) for i,j in zip(R,R[1:]))
    assert sq(R[-1],R[0],1)
assert all(S[i][0]!=S[j][0] for i,j in zip(path,path[1:]))
for e in (1,2,3):
    for base,R in ((path,path),(inner,path)):
        seq=[w+(z,) for w in product(R,repeat=e-1) for z in base]
        assert len(seq)==len(set(seq))
        assert all(valid(u,v) for u,v in zip(seq,seq[1:]))
        print("depth",e,"reset path",len(seq))
assert height(1)==14 and height(2)==190
print("exact heights",height(1),height(2))
short_left=[0,1,2,5,9,11,16,17,24,26]
short_right=path[1:]
columns={row:path for row in (0,1,2,5,11,17,23,25)}
columns.update({row:short_left for row in (8,14,20)})
columns.update({row:short_right for row in (9,16,21)})
macro=[(i,j) for i in sorted(columns) for j in columns[i]]
assert len(macro)==len(set(macro))==148
assert all(valid(u,v) and any(S[i][0]!=S[j][0] for i,j in zip(u,v)) for u,v in zip(macro,macro[1:]))
def allowed_back_q(u,v):
    return next((sq(i,j,1) for i,j in zip(u,v) if S[i][1]!=S[j][1]),True)
assert allowed_back_q(macro[-1],macro[0])
macro_square=[u+v for u,v in product(macro,repeat=2)]
assert len(macro_square)==len(set(macro_square))==21904
assert all(valid(u,v) for u,v in zip(macro_square,macro_square[1:]))
print('two-digit macro path',len(macro),'its square',len(macro_square))

def ln_reduced(x):
    z=(x-1)/(x+1); assert 0<=z<=F(1,3)
    a=2*sum((z**(2*k+1)/F(2*k+1) for k in range(55)),F(0))
    return a,a+2*z**111/F(111)/(1-z*z)
L2,U2=ln_reduced(F(2))
def ln(x):
    k=x.bit_length()-1
    a,b=ln_reduced(F(x,2**k))
    return a+k*L2,b+k*U2
a=F(473797394875551,625000000000000); f=F("0.0681150585658841330427119")
def upper(u,v,m,fc):
    return ln(u)[1]-fc*ln(v)[0]-(2*a-1)*ln(m)[0]
for u,v,m,fc in ((27,11,437,f),(5,5,19,f),(5,1,23,f),(27,11,437,F("0.065754"))):
    b=upper(u,v,m,fc)
    assert b<0
    n=b.numerator*10**12//b.denominator+1
    assert n<0
    print("strict rational log upper",u,v,m,n,"/ 10^12")

b=2*ln(27)[1]-F("0.063103")*ln(148)[0]-(2*a-1)*2*ln(437)[0]
assert b<0
n=b.numerator*10**12//b.denominator+1
print("strict rational macro log upper",n,"/ 10^12")
