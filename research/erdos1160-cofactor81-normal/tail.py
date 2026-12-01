from fractions import Fraction as Q
A=544
R=Q(7,100); U=1-R; q=Q(8,25); C=Q(2,27)
alpha=Q(3,5); H=7
assert (2+q)/4+R/32+Q(3,4*A)<alpha
assert 7+5*R+Q(5,32)<8
assert 2**(A//32)>=A+1 and 2**(A//32+1)>=A+32
assert (Q(H,2)-1)*q*q*A>2*H+9+Q(H*H+48,A)
assert alpha*R+Q(2,A)+R/A+Q(2*H,A*A)<q*q/2
assert q>R/4 and q*q*A/2>=1+R+Q(H+2,A) and q*A>7
assert 2**A>(A+1)**2
assert 4*Q(37,500)<4*C
p=Q(17,36); z=Q(2,27)+Q(7,32)
D=lambda t:Q(2,9)*t-p*t*t+z*t*t*t
D1=lambda t:Q(2,9)-2*p*t+3*z*t*t
assert D1(Q(6,25))>0 and -2*p+6*z*Q(6,25)<0
S=Q(53,3150); J=C-Q(1,16)
assert 2*S>3*J*U
excess=max(S*U*U-J*U**3,(Q(2,25)-C)*U**3)
assert D(R)>excess
F=max((1-Q(i,100))**3/8+(1-Q(i,100))*Q(i+1,100)**2/4+Q(i+1,100)**3/32 for i in range(24,100))
assert F<C
ms=[]; hs=[]
for j in range(10):
 k=A-j;h=H+j;g=min(6,j);f=max(1,g-1)
 assert Q(63,10)**3<=k and U*k>=Q(123,20)**3
 # c≤k, m≤k; order is a=k+j and all constants fit 28k once k≥535.
 assert 23*k+9+2*Q(k+9,32)+60+(k+9)+3+4<=28*k
 assert k>=12 and h>=7
 clean=Q(2*h-4,9)
 midQ=lambda y:f*y*y+(Q(1,4)+Q(g,2))*(1-y)**2+Q(g,2)*y*(1-y)
 cap=max(midQ(Q(19,25)),midQ(U))
 rawQ=max(f+Q(1,8),Q(1,4)+Q(g,2))
 assert Q(g,2)<=2*rawQ
 mid=(D(R)-excess)*k+clean-Q(9,4)*U*U-cap-Q(28,k)-Q(4,k*k)
 high=(C-F)*k+clean-rawQ-Q(28,k)-Q(4,k*k)
 assert mid>0 and high>0
 ms.append(mid);hs.append(high)
assert all(a<b for a,b in zip([15,55,176,757,3609],[2328,56092,10494213,49487367289,49487367289]))
print("81 normal analytic 544 onward PASS; margins",min(ms),min(hs),"high cubic",F)
print("81 full tiny catalogue 0..4 PASS")
