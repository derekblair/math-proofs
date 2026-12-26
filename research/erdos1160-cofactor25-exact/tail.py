from fractions import Fraction as Q
A=384
R=Q(7,100);q=Q(8,25);U=1-R
mark=Q(1,4)+Q(5,16)*q+R/32+Q(1,2*A)+Q(1,2*A)+(Q(5,16)+Q(12,A))/16
assert mark<Q(2,5)
assert Q(2)+4*q+Q(3,A)<16*Q(2,5)
loss=Q(2,5)*R+Q(9,2*A)+Q(21,4)*R/A+Q(1,4*A)+Q(3,4*A*A)
assert loss<q*q/2
r0=Q(3,2)*q*q*A-11-5*q-Q(32,A)
assert r0>0
assert q*q*A/2>=1+R+Q(7,A)
assert q*A>7
C=Q(2,27); S=Q(53,3150); J=C-Q(1,16)
assert Q(63,10)**3<=A and U*A>=Q(123,20)**3
assert 2*S>3*J*U
D=lambda t:Q(2,9)*t-Q(25,72)*t*t+Q(145,864)*t*t*t
D1=lambda t:Q(2,9)-Q(25,36)*t+Q(145,288)*t*t
assert D1(Q(6,25))>0 and +(-Q(25,36))+Q(145,144)*Q(6,25)<0
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
qmid=lambda y:2*y*y+(1-y)**2+Q(3,4)*y*(1-y)
assert max(qmid(Q(19,25)),qmid(U))<Q(179,100)
mid=(D(R)-excess)*A+Q(2,3)-Q(9,4)*U*U-Q(179,100)-Q(9,A)-Q(8,A*A)
assert mid>0
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/8+Q(i+1,100)**3/32 for i in range(24,100))
high=(C-F)*A+Q(2,3)-Q(17,8)-Q(9,A)-Q(8,A*A)
assert high>0
print("25 analytic PASS",mark,loss,r0,mid,F,high)
