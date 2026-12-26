from fractions import Fraction as Q
A=256
R=Q(7,100);q=Q(8,25);U=1-R
mark=Q(1,2)+(Q(1,4)+Q(1,36))*q+R/16+Q(3,4*A)+Q(1,4*A)+(Q(5,16)+Q(6,A))/36
assert mark<Q(61,100)
def loss(m,a):
 t=Q(m,a)
 return Q(29,50)*t+t*t/16+Q(8317,400)/(m*a)+Q(7,4)*t/a+Q(19,2)/(a*a)+Q(28,m*a*a)
f0=loss(6,A);f1=loss(R*A,A)
assert max(f0,f1)<q*q/2
assert q*q*A/2>=1+R+Q(6,A)
assert q*A>7
C=Q(2,27); S=Q(53,3150); J=C-Q(1,16)
assert Q(63,10)**3<=A and U*A>=Q(123,20)**3
assert 2*S>3*J*U
D=lambda t:Q(2,9)*t-Q(17,36)*t*t+Q(113,432)*t*t*t
D1=lambda t:Q(2,9)-Q(17,18)*t+Q(113,144)*t*t
assert D1(Q(6,25))>0 and -Q(17,18)+Q(113,72)*Q(6,25)<0
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
mid=(D(R)-excess)*A+Q(4,9)-Q(9,4)*U*U-Q(1,2)-Q(5,A)-Q(8,A*A)
assert mid>0
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/4+Q(i+1,100)**3/16 for i in range(24,100))
high=(C-F)*A+Q(4,9)-Q(5,8)-Q(5,A)-Q(8,A*A)
assert high>0
print("C9 faithful analytic PASS",mark,f0,f1,mid,F,high)
