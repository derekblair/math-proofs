import sympy as sp
from fractions import Fraction as F
# DRG feasibility {6,5,5,5;1,1,1,3}
b=[6,5,5,5];c=[1,1,1,3];k=6
a=[0]+[k-b[i]-c[i-1] for i in range(1,4)]+[k-c[3]]
L=sp.zeros(5,5)
for i in range(5):
    L[i,i]=a[i]
    if i<4: L[i,i+1]=b[i]
    if i>0: L[i,i-1]=c[i-1]
print("a=",a)
kk=[1];
for i in range(4): kk.append(kk[-1]*b[i]//c[i])
n=sum(kk); print("k_i",kk,"n",n)
x=sp.symbols('x')
cp=sp.factor(L.charpoly(x).as_expr()); print("charpoly",cp)
for ev in sp.Poly(L.charpoly(x).as_expr(),x).nroots():
    ev=sp.nsimplify(ev) if abs(sp.im(ev))<1e-12 else ev
    # multiplicity via standard sequence u_i
    th=sp.re(sp.N(ev,30)); u=[1,th/k]
    for i in range(1,4): u.append(((th-a[i])*u[i]-c[i-1]*u[i-1])/b[i])
    m=n/sum(kk[i]*u[i]**2 for i in range(5))
    print("theta=%.6f mult=%.6f"%(float(th),float(m)))
print("8-cycles through v:",250*3,"total",sp.Rational(n*750,8))
