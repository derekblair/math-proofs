from fractions import Fraction as Q
q=Q(8,25)
C=Q(2,27)
S=Q(53,3150)
J=C-Q(1,16)
def check(name,A,R,d0,H,g,cap,lin,mark,loss,Fboundary,cleanQ):
 U=1-R
 assert mark<Fboundary
 assert loss<q*q/2
 assert q*q*A/2>=1+R+Q(H+2,A)
 assert q*A>7
 assert Q(63,10)**3<=A and U*A>=Q(123,20)**3
 assert 2*S>3*J*U
 p=Q(2,9)+Q(1,2*d0)
 r=C+Q(3,8*d0)
 D=lambda t:Q(2,9)*t-p*t*t+r*t*t*t
 D1=lambda t:Q(2,9)-2*p*t+3*r*t*t
 assert D1(Q(6,25))>0 and -2*p+6*r*Q(6,25)<0
 excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
 qmid=lambda y:(g-1)*y*y+(Q(1,4)+Q(g,d0))*(1-y)**2+Q(g,d0)*y*(1-y)
 assert max(qmid(Q(19,25)),qmid(U))<cap
 mid=(D(R)-excess)*A+cleanQ-Q(9,4)*U*U-cap-Q(lin,A)-Q(4,A*A)
 assert mid>0
 F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/(2*d0)+Q(i+1,100)**3/(8*d0) for i in range(24,100))
 rawQ=max(g-1+Q(1,8),Q(1,4)+Q(g,d0))
 high=(C-F)*A+cleanQ-rawQ-Q(lin,A)-Q(4,A*A)
 assert high>0
 print(name,"analytic PASS",mark,loss,mid,F,high)
A=384;R=Q(13,200)
mark=Q(1,5)+q/10+Q(7,25)+R/40+Q(9,20*A)+Q(4,5*A)+(Q(5,16)+Q(10,A))/25
coef=Q(32,5)+Q(259,25)*R+Q(1,5)-Q(9,2)*q*q/R
assert coef>=0
loss=Q(27,50)*R+coef/A+Q(3,5*A*A)
assert Q(9,2)*q*q*A>30+Q(130,A)
check("uniform cubic",A,R,5,11,4,Q(67,25),18,mark,loss,Q(27,50),2)
A=448;R=Q(7,100)
mark=Q(1,4)+Q(11,64)*q+R/32+Q(1,2*A)+Q(1,2*A)+(Q(5,16)+Q(37,A))/64
assert Q(2)+7*q+Q(8,A)<16*Q(33,100)
loss=Q(33,100)*R+Q(15,4*A)+Q(57,16)*R/A+Q(1,8*A)+Q(3,8*A*A)
assert 2*q*q*A>25+7*q+Q(135,A)
assert Q(5,2)*q*q*A>15+7*q+Q(58,A)
check("125",A,R,4,7,4,Q(67,25),14,mark,loss,Q(33,100),Q(10,9))
A=320;R=Q(7,100)
mark=Q(1,3)+q/4+R/24+Q(7,12*A)+Q(2,3*A)+(Q(5,16)+Q(27,A))/36
assert 6*q+Q(10,A)<9*Q(9,20)
loss=Q(9,20)*R+Q(5,A)+Q(19,3)*R/A+Q(1,6*A)+Q(3,6*A*A)
assert Q(3,2)*q*q*A>25+6*q+Q(160,A)
assert Q(7,2)*q*q*A>19+6*q+Q(90,A)
check("343",A,R,3,9,3,Q(181,100),10,mark,loss,Q(9,20),Q(14,9))
g=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
assert all(g[a]*2**(7*a+3)<g[10] for a in range(5))
assert all(x<g[min(10,a+7)] for a,x in enumerate([5,15,56,199,963]))
assert all(x<g[min(10,a+9)] for a,x in enumerate([5,15,38]))
print("cubic small catalogue PASS")
