from fractions import Fraction as F
from math import comb,ceil
def half(t,e,V):
    return sum(c*sum(F((-1)**j*comb(t-k+e,j),2**(k+j+1)*(k+j+1))
                 for j in range(t-k+e+1)) for k,c in enumerate(V))
def one(k):
    return (1-F(1,2)**(k+1))/(k+1)
def bip(a,b,e):
    return one(a+e)+one(b+e)-one(a+b+e)
assert all(l+(t-l)*(l//2)+(t-l)**2//4<=cap for t,cap in ((10,21),(11,26))
           for l in range(5,t+1,2))
assert half(11,0,(1,11,29,28))>F(11,50)
assert half(10,1,(1,10,24,19))>F(10,50)
assert bip(5,6,0)==F(25517,114688)>F(11,50)
assert bip(5,5,1)==F(22957,114688)>F(10,50)
for l in range(3,13):
    t=12-l
    V=(1,t,comb(t,2)-t*t//4,max(0,ceil(comb(t,3)-F(t*(t-1)**2,8))))
    V=V[:t+1]
    assert half(t,l-1,V)>F(12-l,50)
assert sum(F(x,13*comb(12,k)) for k,x in enumerate((1,12,30,39)))==F(579,2860)>F(1,5)
assert F(2)+(10*F(5,65))==F(36,13)
print("PASS exact independent-sampling margins at all thirteen lone degrees and odd-cycle caps")
