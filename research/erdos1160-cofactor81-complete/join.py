from fractions import Fraction as Q
A=384
R=Q(13,200); U=1-R; q=Q(8,25); C=Q(2,27)
beta=Q(1,4); lam=Q(1,4)
D=lambda t:Q(2,9)*t-Q(17,36)*t*t+(C+Q(7,32))*t**3
assert Q(2,9)-2*Q(17,36)*Q(6,25)+3*(C+Q(7,32))*Q(6,25)**2>0
assert -2*Q(17,36)+6*(C+Q(7,32))*Q(6,25)<0
S=Q(53,3150); J=C-Q(1,16)
assert 2*S>3*J*U and U*(A-5)>=Q(123,20)**3
exc=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/4+Q(i+1,100)**3/32 for i in range(24,100))
Qout=lambda y:2*y*y+Q(5,4)*(1-y)**2+y*(1-y)
cm=max(Qout(Q(19,25)),Qout(U))
outer=[]
for j in (3,4,5):
 k=A-j
 assert Q(63,10)**3<=k
 # All linear terms and polynomial census fit 11k+40 including clean share.
 assert 9*A+12*Q(A,32)+37<11*k+40
 Y=Q(2*(7+j)-4,9)
 outer.extend([(D(R)-exc)*k+Y-Q(9,4)*U*U-cm-Q(11,k)-Q(40,k*k),(C-F)*k+Y-Q(17,8)-Q(11,k)-Q(40,k*k)])
assert lam+2*beta+R/32<Q(19,25)
assert R*R*(Q(1,4)+Q(1,2)+2*beta)<Q(3,500)
pen=Q(19,25)*R*R
inner=[(D(R)-exc-pen)*A+Q(10,9)-Q(9,4)*U*U-Q(1,2)-Q(3,500)-Q(12,A)-Q(40,A*A),
       (C-F-pen)*A+Q(10,9)-Q(5,8)-Q(3,500)-Q(12,A)-Q(40,A*A)]
assert all(t>0 for t in outer+inner)
assert Q(1,2)+q/4+R/32+Q(3,4*A)<Q(59,100)
assert lam+beta*(1+q+R)+R/32+(Q(1,4)+Q(1,2)+2*beta)/A<Q(61,100)
assert 3+3*q+2*R+Q(18,A)<36*Q(33,100)
assert 1+q<4*Q(59,100)
assert 4*q+7*R+Q(11,32)<5
assert Q(5,2)*q*q*A>14+6+Q(85,A)
assert Q(61,100)*R+Q(2,A)+2*R/A+Q(14,A*A)<q*q/2
assert q>R/4 and q*q*A/2>=1+2*R+Q(9,A)
assert 10*(A+1)**3*2*(A+4)<2**(A+3)
assert Q(A+2,A+1)**3*Q(A+5,A+4)<2
assert all(4*(a//2+1)+4<=2*(a+4) for a in range(100))
assert 26*8<2**8
assert 1+4*q+Q(12,A)<Q(59,100)*4+5
print("81 E0 dominance and joint reserve PASS",min(inner))
