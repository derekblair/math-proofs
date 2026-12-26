from fractions import Fraction as F
from math import factorial
def exp(x,L=32):
    low=sum(x**j/factorial(j) for j in range(L+1))
    high=low+x**(L+1)/factorial(L+1)/(1-x/(L+2))
    return low,high
assert exp(F(7,10))[0]>2
assert exp(F(9,5))[0]>6
assert exp(F(8,3))[0]>F(100,7)
assert exp(F(1))[0]>F(8,3)
lo,hi=F(17147,10000),F(17149,10000)
assert exp(lo)[1]<F(50,9)<exp(hi)[0]
c=F(9,50); x=F(1,40)
assert c*(1+lo)>F(39,80)
assert exp(hi*x)[1]<F(104381,100000)
assert F(98742,100000)**2<1-x
m=F(98742,100000)-(1-c)*(1-x)-c*F(104381,100000)
assert m==F(171,5000000)>0
assert F(1,4)+F(3,4)*F(13,45)==F(7,15)<F(15,32)
assert F(11,20)*F(13,16)<F(15,32)
assert F(5,8)*F(3,4)==F(15,32)<F(39,80)
assert F(9,20)+F(1,10)*F(3,8)==F(39,80)
assert F(11,24)+F(7,20)/12==F(39,80)
print('Exact one-sided cutoff margin',m)
