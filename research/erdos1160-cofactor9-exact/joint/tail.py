from fractions import Fraction as Q
A=320
R=Q(7,100);q=Q(8,25);U=1-R
mark=Q(1,2)+Q(3,8)*q+R/32+Q(9,16*A)+Q(1,2*A)+(Q(5,16)+Q(10,A))/16
assert mark<Q(33,50)
assert Q(1)+2*q+Q(2,A)<4*Q(33,50)
def loss(m,a):
 t=Q(m,a)
 return Q(29,50)*t+t*t/32+Q(2,a)+Q(4237,400)/(m*a)+Q(25,16)*t/a+Q(10,a*a)+Q(32,m*a*a)
f0=loss(4,A);f1=loss(R*A,A)
assert max(f0,f1)<q*q/2
assert q*q*A>Q(14)+2*q+Q(44,A)
assert q*q*A>Q(9)+4*q+Q(22,A)
assert q*q*A/2>=1+R+Q(6,A)
assert q*A>7
C=Q(2,27); S=Q(53,3150); J=C-Q(1,16)
assert Q(63,10)**3<=A and U*A>=Q(123,20)**3
assert 2*S>3*J*U
D=lambda t:Q(2,9)*t-Q(17,36)*t*t+Q(253,864)*t*t*t
D1=lambda t:Q(2,9)-Q(17,18)*t+Q(253,288)*t*t
assert D1(Q(6,25))>0 and -Q(17,18)+Q(253,144)*Q(6,25)<0
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
qmid=lambda y:y*y+Q(17,16)*(1-y)**2+y*(1-y)
assert max(qmid(Q(19,25)),qmid(U))<Q(47,50)
mid=(D(R)-excess)*A+Q(4,9)-Q(9,4)*U*U-Q(47,50)-Q(6,A)-Q(8,A*A)
assert mid>0
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/4+Q(i+1,100)**3/32 for i in range(24,100))
high=(C-F)*A+Q(4,9)-Q(9,8)-Q(6,A)-Q(8,A*A)
assert high>0
print("E9 analytic PASS",mark,f0,f1,mid,F,high)
