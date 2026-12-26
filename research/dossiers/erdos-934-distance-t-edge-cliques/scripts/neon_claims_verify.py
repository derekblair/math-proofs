# Verify Neon E934-4 claims: (1) Phi(A_-/Δ) -> -80 ; (2) Phi(h) >= 0 for every deg<=3 polynomial h>=0 on [-1,1]
#   (via the Markov–Lukács generators); also Phi formula 32h(1)+128h(-1/2)+864h(0)+288h'(0) checked against exact spectral sums.
from pk import krein
import mpmath as mp
def PhiD(D,g):
    r,m,q=krein(D,D//2)
    return float(sum(g(r[k])*m[k]*q[(3,3,k)] for k in range(4)))
def Phi_formula(h,dh): return 32*h(1)+128*h(-0.5)+864*h(0)+288*dh(0)
for D in [256,4096,65536]:
    print(D,'Phi(A_-/D)=',round(PhiD(D,lambda t:max(0.0,-float(t))/D),4),
          ' Phi(P_<0)=',round(PhiD(D,lambda t:1.0 if t<0 else 0.0),2),' (−144√Δ+128 =',round(-144*D**0.5+128,2),')')
# generators
import random
for a in [-1,-0.5,0,0.1,0.25,0.4,0.7,1]:
    for s in (1,-1):
        h=lambda u,a=a,s=s:(1+s*u)*(u-a)**2; dh=lambda u,a=a,s=s: s*(u-a)**2+2*(1+s*u)*(u-a)
        print(f"a={a:5} (1{'+' if s>0 else '-'}u)(u-a)^2: formula {Phi_formula(h,dh):9.3f}  closed form {(80 if s>0 else 48)*(4*a-1)**2:9.3f}  exact Δ=65536 {PhiD(65536,lambda t,h=h:h(float(t)/65536)):9.3f}")
print('Phi(1-u)=',Phi_formula(lambda u:1-u,lambda u:-1),' Phi(1+u)=',Phi_formula(lambda u:1+u,lambda u:1),' Phi(1-u^2)=',Phi_formula(lambda u:1-u*u,lambda u:-2*u))
