from fractions import Fraction as F
from math import comb
def shift(coeffs, b):
    return tuple(sum(coeffs[i]*comb(len(coeffs)-i-1,j)*b**(len(coeffs)-i-1-j)
                for i in range(len(coeffs)-j)) for j in range(len(coeffs)-1,-1,-1))
def poly(coeffs,a):
    r=0
    for c in coeffs:
        r=r*a+c
    return r
q5=[F(81,25000),-F(273,50),-18]
q3=[F(27,2500),-F(173,50),-8]
assert shift(q5,1700)==(F(81,25000),F(1389,250),F(318,5))
assert shift(q3,350)==(F(27,2500),F(41,10),104)
low2=[F(37,135000),-F(4374,135000),-F(255000,135000),-F(295000,135000)]
low3=[F(37,135000),F(25626,135000),-F(225000,135000),-F(405000,135000)]
for arr,b,h in [(low2,350,2),(low3,1700,3)]:
    assert min(shift(arr,b))>0
    for a in [0,1,2,3]:
        Q=F(2,27)*(a+h)**3-F(4,9)*(a+h)**2
        assert poly(arr,a)==Q-F(369,5000)*a**3-F(81,2500)*a*a-a-1
# Eigenvalue-pair formula tests with exact multiplicity count.
for s in range(8):
    for t in range(8):
        eig=[0]*s+[i for i in (1,2,3,4) for _ in range(t)]
        D=sum((x+y)%5==0 for i,x in enumerate(eig) for y in eig[i:])
        assert D==s*(s+1)//2+2*t*t
        assert 10*(F(s*s,2)+2*t*t)>=(s+4*t)**2
print("SYLOW2-WEIGHTED-SCALARS-PASS")
