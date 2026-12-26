# symbolic intersection numbers p^k_ij for {D,D-1,D-1;1,1,D/2} as rational functions of D; check >=0 for all even D>=4
import sympy as sp
D,x=sp.symbols('D x',positive=True)
b=[D,D-1,D-1,0]; c=[0,1,1,D/2]; a=[sp.simplify(D-b[i]-c[i]) for i in range(4)]
v=[sp.Integer(1),x]
for i in range(1,3): v.append(sp.expand((x*v[i]-b[i-1]*v[i-1]-a[i]*v[i])/c[i+1]))
minp=sp.expand(x*v[3]-b[2]*v[2]-a[3]*v[3])
bad=[]
for i in range(4):
  for j in range(i,4):
    r=sp.Poly(sp.rem(sp.expand(v[i]*v[j]),minp,x),x)
    for k in range(3,-1,-1):
        lc=sp.Poly(v[k],x).coeff_monomial(x**k); ck=sp.factor(r.coeff_monomial(x**k)/lc)
        r=r-sp.Poly(sp.expand(ck*v[k]),x)
        num,den=sp.fraction(sp.together(ck))
        # check nonnegativity for integer even D in [4,10^4] and leading sign
        vals=[ck.subs(D,d) for d in range(4,400,2)]
        neg=[d for d,val in zip(range(4,400,2),vals) if val<0]
        lead=sp.limit(ck/ D**3 if True else ck, D, sp.oo)
        print(f"p^{k}_{i}{j} =",ck, "| neg at even D<400:",neg[:5])
        if neg: bad.append((i,j,k))
print("NEGATIVE:",bad)
