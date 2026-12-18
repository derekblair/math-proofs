from fractions import Fraction as Q
A=256
R=Q(7,100);q=Q(8,25);U=1-R
mark=Q(1,3)+Q(2,9)*q+R/24+Q(7,12*A)+Q(1,3*A)+(Q(5,16)+Q(11,A))/36
assert mark<Q(11,25)
assert 2*q+Q(3,A)<9*Q(11,25)
loss=Q(11,25)*R+Q(4,A)+Q(49,12)*R/A+Q(1,6*A)+Q(3,6*A*A)
assert loss<q*q/2
assert Q(3,2)*q*q*A>19+2*q+Q(90,A)
assert 2*q*q*A>13+5*q+Q(43,A)
assert q*q*A/2>=1+R+Q(8,A)
assert q*A>7
C=Q(2,27); S=Q(53,3150); J=C-Q(1,16)
assert Q(63,10)**3<=A and U*A>=Q(123,20)**3
assert 2*S>3*J*U
D=lambda t:Q(2,9)*t-Q(7,18)*t*t+Q(43,216)*t*t*t
D1=lambda t:Q(2,9)-Q(7,9)*t+Q(43,72)*t*t
assert D1(Q(6,25))>0 and -Q(7,9)+Q(43,36)*Q(6,25)<0
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
qmid=lambda y:y*y+Q(11,12)*(1-y)**2+Q(2,3)*y*(1-y)
assert max(qmid(Q(19,25)),qmid(U))<Q(23,25)
mid=(D(R)-excess)*A+Q(8,9)-Q(9,4)*U*U-Q(23,25)-Q(7,A)-Q(5,A*A)
assert mid>0
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/6+Q(i+1,100)**3/24 for i in range(24,100))
high=(C-F)*A+Q(8,9)-Q(9,8)-Q(7,A)-Q(5,A*A)
assert high>0
print("49 analytic PASS",mark,loss,mid,F,high)
