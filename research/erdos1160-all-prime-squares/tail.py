from fractions import Fraction as Q
A=320
R=Q(7,100);q=Q(8,25);U=1-R
mark=Q(1,5)+q/10+Q(4,25)+R/40+Q(9,20*A)+Q(3,5*A)+(Q(5,16)+Q(8,A))/25
assert mark<Q(43,100)
loss=Q(43,100)*R+Q(24,5*A)+Q(147,25)*R/A+Q(1,5*A)+Q(3,5*A*A)
assert loss<q*q/2
assert Q(5,2)*q*q*A>19+Q(56,A)
assert q*q*A/2>=1+R+Q(9,A)
assert q*A>7
C=Q(2,27); S=Q(53,3150); J=C-Q(1,16)
assert Q(63,10)**3<=A and U*A>=Q(123,20)**3
assert 2*S>3*J*U
D=lambda t:Q(2,9)*t-Q(29,90)*t*t+Q(161,1080)*t*t*t
D1=lambda t:Q(2,9)-Q(29,45)*t+Q(161,360)*t*t
assert D1(Q(6,25))>0 and -Q(29,45)+Q(161,180)*Q(6,25)<0
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
qmid=lambda y:2*y*y+Q(17,20)*(1-y)**2+Q(3,5)*y*(1-y)
assert max(qmid(Q(19,25)),qmid(U))<Q(89,50)
mid=(D(R)-excess)*A+Q(10,9)-Q(9,4)*U*U-Q(89,50)-Q(11,A)-Q(4,A*A)
assert mid>0
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/10+Q(i+1,100)**3/40 for i in range(24,100))
high=(C-F)*A+Q(10,9)-Q(17,8)-Q(11,A)-Q(4,A*A)
assert high>0
g=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
assert all(g[a]*2**(4*a+1)<g[a+7] for a in range(4))
print("uniform square analytic PASS",mark,loss,mid,F,high)
