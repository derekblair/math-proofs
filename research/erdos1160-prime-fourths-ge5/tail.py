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

A=448; R=Q(2,25); g=6
alpha=Q(2,5)
# At d <= .32a, a positive moving marker <= alpha*m^2*a+8a+42.
assert Q(58,150)+R/24+Q(7,12*A)<alpha
assert 7+5*R+Q(5,32)<8
assert 2**(A//32)>=A+1 and 2**(A//32+1)>=A+32
assert Q(37,500)<C
for H,d0 in [(10,4),(12,3),(14,5)]:
 U=1-R
 qm=lambda y:(g-1)*y*y+(Q(1,4)+Q(g,d0))*(1-y)**2+Q(g,d0)*y*(1-y)
 cap=max(qm(Q(19,25)),qm(U))+Q(1,100)
 # Reserve lower: (m/2+H/2-1)d^2 -2(m+H)a -(m+H)^2 -3.
 # Extra H tranche prepays all remaining constant and m-independent losses, including share.
 assert (Q(H,2)-1)*q*q*A>2*H+9+Q(H*H+48,A)
 loss=alpha*R+Q(2,A)+R/A+Q(2*H,A*A)
 assert q-Q(R,2*d0)>0
 assert 2**A>(A+1)**2
 check("quartic H"+str(H),A,R,d0,H,g,cap,33,alpha,loss,Q(41,100),Q(2*H-4,9))
print("quartic unified analytic 448 onward PASS")
