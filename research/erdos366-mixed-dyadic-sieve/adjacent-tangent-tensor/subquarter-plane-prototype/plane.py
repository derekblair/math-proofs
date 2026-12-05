"""Exact small plane-curve enumerator; no oracle point is used in discovery."""
from itertools import product
from sympy import Matrix, Poly, symbols, resultant, nextprime, solve_poly_system
from sympy.matrices.normalforms import hermite_normal_form
from lll_fraction import lll,gso
x,y=symbols('x y')

def aux(F,a,b,p,B,degree=2):
    F=Poly(F,x,y);data=[(i,j,int(c)) for (i,j),c in F.terms()]
    lead=F.LM(order="grlex").exponents
    mons=[(i,d-i) for d in range(degree+1) for i in range(d+1)
          if not (i>=lead[0] and d-i>=lead[1])]
    n=len(mons);Q=p**n
    Fy=F.diff(y)
    b0=b
    for j in range(1,n):
        q=p**j
        v=int(F.eval({x:a,y:b0}))
        assert v%q==0
        b0+=q*((-(v//q)*pow(int(Fy.eval({x:a,y:b0}))%p,-1,p))%p)
    g=[b0]+[0]*(n-1); xx=[a,1]+[0]*(n-2)
    def mul(s,t):
        return [sum(s[j]*t[i-j] for j in range(i+1))%Q for i in range(n)]
    def pw(a,e):
        b=[1]+[0]*(n-1)
        for _ in range(e):b=mul(b,a)
        return b
    def err():
        u=[0]*n
        for i,j,c in data:
            for k,w in enumerate(mul(pw(xx,i),pw(g,j))):u[k]=(u[k]+c*w)%Q
        return u
    inv=pow(int(Fy.eval({x:a,y:b0}))%Q,-1,Q)
    for j in range(1,n):g[j]=-err()[j]*inv%Q
    assert not any(err())
    W=[mul(pw(xx,i),pw(g,j)) for i,j in mons]
    src=Matrix(n,2*n,lambda i,j: p**j*W[i][j] if j<n else Q*int(i==j-n))
    H=hermite_normal_form(src)
    assert abs(H.det())>=p**(n*(n-1)//2)
    E=Matrix.diag(*[B**(degree-i-j) for i,j in mons])
    R,T=map(Matrix,lll((E*H).T.tolist()))
    assert T*(E*H).T==R and abs(T.det())==1
    _,norm2,_=gso(R.tolist())
    assert norm2[-1]>n*B**(2*degree)
    row=(H*T.T).inv()[n-1,:]
    return Poly(sum(row[k]*x**i*y**j for k,(i,j) in enumerate(mons)),x,y)

def integers(P,z,B):
    W=Poly(P,z)
    assert not W.is_zero
    return (int(k) for k in W.ground_roots() if k.is_Integer and abs(k)<=B)

def intersections(F,G,B):
    r=resultant(F.as_expr(),G.as_expr(),y)
    for a in integers(r,x,B):
        f=Poly(F.as_expr().subs(x,a),y);g=Poly(G.as_expr().subs(x,a),y)
        assert not(f.is_zero and g.is_zero)
        for b in integers((g if f.is_zero else f).as_expr(),y,B):
            if f.eval(b)==g.eval(b)==0:yield a,b

def solve(F,B,first_prime=23):
    """Templates assume an absolutely irreducible plane curve of degree at least 3."""
    F=Poly(F,x,y).primitive()[1];Fx=F.diff(x);Fy=F.diff(y)
    maxgrad=max(sum(abs(int(c))*B**(i+j) for (i,j),c in G.terms()) for G in (Fx,Fy))
    primes=[]; bound=1;p=int(nextprime(first_prime-1))
    while bound<=maxgrad:
        primes.append(p);bound*=p;p=int(nextprime(p))
    singular=set()
    for a,b in solve_poly_system([F.as_expr(),Fx.as_expr(),Fy.as_expr()],x,y) or []:
        if a.is_Integer and b.is_Integer and abs(a)<=B and abs(b)<=B:
            assert F.eval({x:a,y:b})==0
            singular.add((int(a),int(b)))
    found=set(singular); charts=0
    for p in primes:
        for a in range(p):
            V=Poly(F.as_expr().subs(x,a),y,modulus=p)
            if V.is_zero:bs=range(p)
            else:
                bs=[int(-g.nth(0))*pow(int(g.nth(1)),-1,p)%p
                    for g,m in V.factor_list()[1] if g.degree()==1]
            for b in bs:
                if int(Fy.eval({x:a,y:b}))%p:
                    H=aux(F,a,b,p,B)
                    found.update((u,v) for u,v in intersections(F,H,B) if u%p==a and v%p==b)
                elif int(Fx.eval({x:a,y:b}))%p:
                    G=Poly(F.as_expr().xreplace({x:y,y:x}),x,y)
                    H=aux(G,b,a,p,B)
                    found.update((v,u) for u,v in intersections(G,H,B) if u%p==b and v%p==a)
                else:continue
                charts+=1
    return found,primes,charts,len(singular)

if __name__=="__main__":
    B=21
    for f in [y-x**3,y*y-x**3+2,y*y-x**3,y**3-x*x+2,x**3-y*y-1]:
        a,p,n,s=solve(f,B)
        pol=Poly(f,x,y)
        oracle={(i,j) for i,j in product(range(-B,B+1),repeat=2) if pol.eval({x:i,y:j})==0}
        assert a==oracle
        print(str(f),len(a),"primes",p,"smooth classes",n,"singular",s,flush=True)
