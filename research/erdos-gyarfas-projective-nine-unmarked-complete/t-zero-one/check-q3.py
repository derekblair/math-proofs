from itertools import product
from math import comb

def hit(d,j):
    return any(2*d-j <= k <= 3*d-2*j for k in (4,8,16))

for d,js in ((8,range(2,5)), (9,range(2,6)), (11,(6,7)), (12,(8,9)),
             (10,(4,5,6,7)), (7,(6,)), (11,(7,)), (10,(7,))):
    assert all(hit(d,j) for j in js)
assert 4+2*(3+3)==16
assert -8+2*(2+3+6)==14
rows=[]
for h,b3,b6,S,m,E in product(range(4),range(4),range(2),range(2),
                             range(4),range(16)):
    B=b3+b6; P=S+3*m+E
    a=comb(h,2); b=min(h*B,2*h+h*b6)
    if b6 and b3>1 or S and b3>1 or not m and E or h>P or h<P and S+m<2:
        continue
    r=6-(2*h+3*b6+2*S)
    if not 0<=r<=E or 4*h+3*b3+6*b6+5*S+2*r>18:
        continue
    if 7*m+3*E>4+2*(a+B)-S or 6*m+4*E>12+2*S+2*a+b:
        continue
    F=3+P+B+S+m
    if max(4,5 if P else 0,6 if B else 0,7 if S else 0,
           9+(E+m-1)//m if m else 0)>=F:
        continue
    rows.append((h,b3,b6,S,m,E))
assert rows==[(2,1,0,1,1,0),(3,2,0,0,2,0)]
print('Nine-U T=0 Q=3: strengthened cut and independent two residual rows verified')
