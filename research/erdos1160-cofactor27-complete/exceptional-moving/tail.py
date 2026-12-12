from fractions import Fraction as Q
A=384
R=Q(13,200); U=1-R; d=Q(8,25)
C=Q(2,27); S=Q(53,3150); J=C-Q(1,16)
assert 2*S>3*J*U
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
def midd(cross,cube,signed,charge,linear):
 p=Q(2,9)+cross; r=C+cross-cube
 D=lambda t:Q(2,9)*t-p*t*t+r*t*t*t
 assert Q(2,9)-2*p*Q(6,25)+3*r*Q(6,25)**2>0
 assert -2*p+6*r*Q(6,25)<0
 assert D(R)-excess-charge>0
 answer=(D(R)-excess-charge)*A+Q(2,3)-Q(9,4)*U*U-signed-Q(linear,A)-Q(12,A*A)
 assert answer>0
 return answer
def high(cross,cube,signed,charge,linear):
 F=max((1-Q(i,100))**3/8+cross*(1-Q(i,100))*Q(i+1,100)**2+cube*Q(i+1,100)**3 for i in range(24,100))
 assert C-F-charge>0
 answer=(C-F-charge)*A+Q(2,3)-signed-Q(linear,A)-Q(12,A*A)
 assert answer>0
 return answer
E=lambda c:Q(37,24)*c*c+(1-c)**2/3+c*(1-c)
assert max(E(Q(19,25)),E(U))<Q(71,50)
eMid=midd(Q(1,16),Q(7,512),Q(71,50),0,8)
eHigh=high(Q(1,16),Q(7,512),Q(5,3),0,8)
pen=(Q(23,80)+Q(7,512)*R)*R*R
assert Q(117,320)*R*R<Q(1,500)
bMid=midd(Q(1,4),Q(1,32),Q(251,500),pen,12)
bHigh=high(Q(1,4),Q(1,32),Q(627,1000),pen,12)
assert Q(1,2)+d/4+R/32<Q(583,1000)
assert Q(7,40)+Q(9,80)*(d+R)+Q(7,512)*R<Q(11,50)
assert Q(583,1000)+Q(3,4*A)<Q(59,100)
loss=Q(583,1000)*R+(3+Q(57,25)*2*R+Q(3,4)*2*R+Q(21,100)+Q(1,10))/A+Q(33,10*A*A)
assert loss<d*d/2
assert d*d*A/2>1+2*R+Q(7,A)
assert Q(1,4)*2*R+Q(4,10*A)<d
print("moving exceptional analytic PASS",eMid,eHigh,bMid,bHigh,loss)
