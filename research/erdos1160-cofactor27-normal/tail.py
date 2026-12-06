from fractions import Fraction as Q
A=448
R=Q(13,200);q=Q(8,25);U=1-R
mark=Q(1,2)+Q(7,16)*q+R/32+Q(3,4*A)+Q(3,4*A)+(Q(5,16)+Q(25,A))/16
assert mark<Q(17,25)
assert 1+5*q+Q(7,A)<4*Q(17,25)
linloss=Q(9,2)+Q(21,4)*R+Q(1,4)-Q(3,2)*q*q/R
assert linloss>=0
loss=Q(17,25)*R+linloss/A+Q(3,4*A*A)
assert loss<q*q/2
assert q*q*A>16+5*q+Q(62,A)
assert Q(3,2)*q*q*A>11+5*q+Q(34,A)
assert q*q*A/2>=1+R+Q(7,A)
assert q*A>7
C=Q(2,27); S=Q(53,3150); J=C-Q(1,16)
assert Q(63,10)**3<=A and U*A>=Q(123,20)**3
assert 2*S>3*J*U
D=lambda t:Q(2,9)*t-Q(17,36)*t*t+Q(253,864)*t*t*t
D1=lambda t:Q(2,9)-Q(17,18)*t+Q(253,288)*t*t
assert D1(Q(6,25))>0 and -Q(17,18)+Q(253,144)*Q(6,25)<0
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
qmid=lambda y:2*y*y+Q(7,4)*(1-y)**2+Q(3,2)*y*(1-y)
assert max(qmid(Q(19,25)),qmid(U))<Q(37,20)
mid=(D(R)-excess)*A+Q(2,3)-Q(9,4)*U*U-Q(37,20)-Q(10,A)-Q(7,A*A)
assert mid>0
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/4+Q(i+1,100)**3/32 for i in range(24,100))
high=(C-F)*A+Q(2,3)-Q(17,8)-Q(10,A)-Q(7,A*A)
assert high>0
g=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
h=[5,15,45,177,775,4725,47937] # verified each row in Appendix A
assert all(x<g[min(10,a+5)] for a,x in enumerate(h))
print('27 full catalogue a0..6 PASS')
print("normal 27 analytic PASS",mark,loss,mid,F,high)
