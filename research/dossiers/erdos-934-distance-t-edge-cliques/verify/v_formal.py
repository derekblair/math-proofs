# [VER934] independent: formal array K4, identity checks, h>=0, own budget.  (new code)
from fractions import Fraction as Fr
import sympy as sp
# 1) generalized Claim-14 identity
J,j,x,y,m,n=sp.symbols('J j x y m n')
f1=(sp.Rational(3,2)*x-m)/(J-m); f2=(sp.Rational(3,2)*y-n)/(J-n)
lhs=sp.simplify(2*(J-m)*(J-n)*(f1+f2-1))
Qp=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-m)+x*(y-n)+2*(x-m)*(y-n)
print("identity residual:",sp.expand(lhs-(Qp-(2*J-x-y)*(J-j))))
# 2) h expansion and nonnegativity
u=sp.symbols('u'); h=(1-u**2)*(u-sp.Rational(1,4))**2
print("h coeffs (u^0..u^4):",[sp.expand(h).coeff(u,k) for k in range(5)])
# min of h on [-1,1]
crit=[c for c in sp.solve(sp.diff(h,u),u) if c.is_real and -1<=c<=1]+[-1,1]
print("h at critical pts:",sorted([(float(c),float(h.subs(u,c))) for c in crit]))
c=[Fr(1,16),Fr(-1,2),Fr(15,16),Fr(1,2),Fr(-1)]
psi=[Fr(1),Fr(-1,2),Fr(1,4),Fr(-1,8)]
def formal(D):
    D=Fr(D); b=[D,D-1,D-1,0]; cc=[0,1,1,D/2]; a=[D-b[i]-cc[i] for i in range(4)]
    L=[[Fr(0)]*4 for _ in range(4)]
    for jj in range(4):
        L[jj][jj]=a[jj]
        if jj+1<4: L[jj+1][jj]=cc[jj+1]
        if jj-1>=0: L[jj-1][jj]=b[jj-1]
    mul=lambda M,v:[sum(M[r][k]*v[k] for k in range(4)) for r in range(4)]
    # A_i as polynomial in A: A_{i+1}=(A A_i - a_i A_i - b_{i-1}A_{i-1})/c_{i+1}; represent operators acting on basis vectors
    # vi(L) e_j computed by recursion on vectors
    def Ai_times(i,vec):
        prev=None; cur=vec[:]  # A_0 vec
        for s in range(i):
            nxt=mul(L,cur); nxt=[nxt[r]-a[s]*cur[r]-(b[s-1]*prev[r] if s>=1 else 0) for r in range(4)]
            nxt=[z/cc[s+1] for z in nxt]; prev,cur=cur,nxt
        return cur
    e=lambda k:[Fr(int(r==k)) for r in range(4)]
    p=[[Ai_times(i,e(jj)) for jj in range(4)] for i in range(4)]  # p[i][j][h]
    k=[Fr(1),D,D*(D-1),D*(D-1)**2/(D/2)]
    G=[sum(psi[i]*psi[jj]*p[i][jj][hh] for i in range(4) for jj in range(4)) for hh in range(4)]
    # walks: L^j e0
    wv=e(0); K=Fr(0); Ms=[]
    for jj in range(5):
        Ms.append(sum(wv[hh]*k[hh]*G[hh]**2 for hh in range(4)))
        K+=c[jj]/D**jj*Ms[-1]; wv=mul(L,wv)
    n=sum(k)
    return K*n/n, [float(Mj*4096/D**(4+jj)) for jj,Mj in enumerate(Ms)], n, p
for D in [16,64,1024,2**14,2**20]:
    K,Ms,n,p=formal(D)
    print(D,"K4/(n D^4)=",float(K/Fr(D)**4)," 4096*M_j/D^4:",[round(z,5) for z in Ms]," p^2_22/D^2=",float(p[2][2][2]/Fr(D)**2)," p^3_22/D^2=",float(p[2][2][3]/Fr(D)**2))
print("target -81/262144 =",-81/262144, " sum c_j*formalM =",float(sum(cj*Mj for cj,Mj in zip(c,[36,9,Fr(9,4),Fr(9,16),Fr(45,32)]))))
