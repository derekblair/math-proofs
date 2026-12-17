# Exact intersection numbers p^k_ij (polynomial algebra mod minimal polynomial) and
# high-precision Krein parameters for DRG array {D,D-1,D-1;1,1,c3}.
import sympy as sp, mpmath as mp
mp.mp.dps=50
x=sp.symbols('x')
def setup(D,c3):
    b=[D,D-1,D-1,0]; c=[0,1,1,c3]; a=[D-b[i]-c[i] for i in range(4)]
    v=[sp.Integer(1),x]
    for i in range(1,3):
        v.append(sp.expand((x*v[i]-b[i-1]*v[i-1]-a[i]*v[i])/c[i+1]))
    minp=sp.expand(x*v[3]-b[2]*v[2]-a[3]*v[3])  # = 0 in algebra
    return a,b,c,v,minp
def pij(D,c3):
    a,b,c,v,minp=setup(D,c3)
    out={}
    for i in range(4):
        for j in range(i,4):
            r=sp.rem(sp.expand(v[i]*v[j]),minp,x)
            # express r in basis v0..v3 (triangular)
            coeffs=[0]*4; r=sp.Poly(r,x)
            for k in range(3,-1,-1):
                lc=sp.Poly(v[k],x).coeff_monomial(x**k)
                ck=r.coeff_monomial(x**k)/lc
                coeffs[k]=sp.nsimplify(ck); r=r-sp.Poly(ck*v[k],x)
            for k in range(4): out[(i,j,k)]=coeffs[k]
    return out,minp
def krein(D,c3):
    a,b,c,v,minp=setup(D,c3)
    roots=sorted([complex(r).real for r in sp.Poly(minp,x).nroots(n=40)],reverse=True)
    k=[sp.Poly(v[i],x).eval(D) for i in range(4)]; n=sum(k)
    # P[l][i]=v_i(theta_l); multiplicities m_l = n / sum_i v_i(th)^2/k_i
    P=[[mp.mpf(str(sp.Poly(v[i],x).eval(sp.Float(th,40)))) for i in range(4)] for th in roots]
    m=[n/ sum(P[l][i]**2/k[i] for i in range(4)) for l in range(4)]
    Q=[[m[j]*P[j][i]/k[i] for j in range(4)] for i in range(4)]  # Q[i][j]
    q={}
    for i in range(4):
     for j in range(4):
      for kk in range(4):
        q[(i,j,kk)]= m[i]*m[j]/n*sum(k[l]*(P[i][l]/k[l])*(P[j][l]/k[l])*(P[kk][l]/k[l]) for l in range(4))
    return roots,m,q
if __name__=="__main__":
    import sys
    for D in [4,8,16,64,256,1024,4096]:
        out,_=pij(D,D//2)
        neg=[(key,val) for key,val in out.items() if val<0]
        lead=sorted(out.items(), key=lambda kv: float(kv[1])/D**3)[:3]
        roots,m,q=krein(D,D//2)
        negq=[(key,float(val)) for key,val in q.items() if val< -1e-30]
        print(D,"neg p:",neg,"| eig",[round(r,3) for r in roots],"mult",[float(t) for t in m],"| neg q:",negq)
