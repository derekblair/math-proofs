"""Round 16: exact checks for agy R3(d): the C'' chain under G1 + D_max = O(1).
(A) symbolic exponent algebra (sympy, exact rationals) for every branch;
(B) exact rational checks of the inequality steps (CS, Hoelder(4,4/3) in 4th-power form,
    sqrt-split in squared form, AM-GM cross term) on random instances;
(C) exact grid check of the final threshold (log2 scale, rational exponents)."""
import random, itertools
from fractions import Fraction as F
import sympy as sp
random.seed(16)
fails=0; checks=0
def ok(c,msg):
    global fails,checks
    checks+=1
    if not c: fails+=1; print("FAIL",msg)
# ---------- (A) symbolic exponent algebra in log2 units: eps=2^{-e t}, zeta*=2^{-b t}; poly(t), c0, K dropped
e,b,a=sp.symbols('e b a',real=True)   # alpha_* = 2^{-a t}
# rho <= 2^t eps/M, M >= alpha_*/eps  => log2 rho <= t(1 - 2e + a)  (units of t)
lrho=1-2*e+a
terms={
 'T0': lrho - sp.Rational(1,2)*e,                       # rho*sqrt(eps)
 'T1': -sp.Rational(1,2)*b + sp.Rational(1,2)*(lrho-e), # sqrt(zeta*)*sqrt(rho*eps)
 'T2': sp.Rational(1,4)*lrho - sp.Rational(3,4)*e,      # rho^{1/4} eps^{3/4}
}
expect_alpha={'T0': sp.Rational(1,2)-sp.Rational(5,4)*e, 'T1': sp.Rational(1,3)-sp.Rational(1,3)*b-e, 'T2': sp.Rational(1,5)-e}  # log2(alpha)/t
expect_thr={'T0':sp.Rational(14,15),'T1':1-b/3,'T2':sp.Rational(13,15)}
for k,ex in terms.items():
    # alpha_* <= Q-term  <=>  -a <= ex   ; solve equality for a
    sol=sp.solve(sp.Eq(-a,ex),a)[0]           # alpha = 2^{-sol t}
    ok(sp.simplify(-sol-expect_alpha[k])==0, f"alpha exponent {k}: {-sol} vs {expect_alpha[k]}")
    # need alpha << 2^{-2t/3}: sol > 2/3  <=> e > thr
    thr=sp.solve(sp.Eq(sol,sp.Rational(2,3)),e)[0]
    ok(sp.simplify(thr-expect_thr[k])==0, f"threshold {k}: {thr} vs {expect_thr[k]}")
    # direction: sol increasing in e (so larger e = smaller eps is the good side)
    ok(sp.diff(sol,e)>0, f"monotone {k}")
# max(1-b/3,14/15) = 14/15 iff b >= 1/5 ; T2 never binding (13/15 < 14/15)
ok(sp.solve(sp.Eq(1-b/3,sp.Rational(14,15)),b)[0]==sp.Rational(1,5),"beta=1/5")
# side branches: rho_{2tau}>1/4 => M <= 2^t eps (log: m<=1-e); C3: alpha_* <= M eps => alpha <= 2^{(1-2e)t}: need 2e-1>2/3 <=> e>5/6
ok(sp.solve(sp.Eq(2*e-1,sp.Rational(2,3)),e)[0]==sp.Rational(5,6),"branch rho>1/4")
# alt C3 branch alpha_*<=t eps/c0 : need e>2/3 ; t eps term in Q: alpha_*<= t^5 eps: e>2/3
ok(sp.Rational(2,3)<sp.Rational(14,15),"alt branches dominated")
# ---------- (B) exact inequality steps
def rnd(): return F(random.randint(0,40),random.randint(1,40))
for trial in range(3000):
    n=random.randint(1,12)
    a_=[rnd() for _ in range(n)]          # d_U(u)/Delta in [0, ...]; clip to [0,1]
    a_=[min(x,F(1)) for x in a_]
    q=[F(random.randint(0,20),random.randint(1,20)) for _ in range(n)]
    z=[x**4 for x in q]                    # zeta = q^4 so zeta^{3/4}=q^3, sqrt(zeta)=q^2 exactly
    # Hoelder(4,4/3): (sum a z^{3/4})^4 <= (sum a^4)(sum z)^3 , and a^4<=a for a in[0,1]
    L=sum(x*y**3 for x,y in zip(a_,q)); ok(L**4 <= sum(x**4 for x in a_)*sum(z)**3, "Hoelder")
    ok(sum(x**4 for x in a_) <= sum(a_), "a^4<=a")
    # CS: (sum a sqrt(zeta))^2 <= (sum a^2)(sum zeta) ; a^2<=a
    L2=sum(x*y**2 for x,y in zip(a_,q)); ok(L2**2 <= sum(x*x for x in a_)*sum(z),"CS")
    # G1 per-root: sum a sqrt(K zeta* zeta)  with zeta*=s^2: = s*sqrt K * sum a sqrt(zeta)
    # averaged G1: (sum a sqrt(b_u))^2 <= (sum a^2)(sum b_u)   (b_u = p_u^2)
    p=[F(random.randint(0,20),random.randint(1,20)) for _ in range(n)]
    ok(sum(x*y for x,y in zip(a_,p))**2 <= sum(x*x for x in a_)*sum(y*y for y in p),"CS avg")
    # sqrt split: sqrt(X+Y)<=sqrt X+sqrt Y  <=> X+Y <= X+Y+2sqrt(XY): squared form with X=x^2,Y=y^2
    x,y=rnd(),rnd(); ok((x*x+y*y) <= (x+y)**2,"sqrt split")
    # cross term sqrt(eps' )*sqrt(eta zeta) <= (eps' + eta zeta)/2 : AM-GM squared: 4uv<=(u+v)^2
    u,v=rnd(),rnd(); ok(4*u*v <= (u+v)**2,"AMGM")
    # Y_lambda split: sum r^2 <= lam*D*sum_{r<lamD} r + D*sum_{r>=lamD} r  for r in [0,D]
    D=random.randint(1,30); lam=F(random.randint(1,D),D)
    r=[random.randint(0,D) for _ in range(n)]
    ok(sum(F(x*x) for x in r) <= lam*D*sum(x for x in r if x<lam*D) + D*sum(x for x in r if x>=lam*D),"Ylam")
    # lambda=sqrt(zeta) optimisation: lam + zeta/lam >= 2 sqrt zeta, equality at lam=sqrt zeta (zeta=q^4 -> sqrt=q^2)
    zz=q[0]**4; 
    if zz>0: ok(q[0]**2 + zz/q[0]**2 == 2*q[0]**2,"lam opt")
# ---------- (C) grid: final threshold.  For e (eps=2^{-e t}) and b, alpha exponent = min over terms; contradiction iff all > 2/3
for e_ in [F(k,60) for k in range(40,61)]:
    for b_ in [F(k,60) for k in range(0,61)]:
        sol={ 'T0':F(1,2)*0+ (F(5,4)*e_-F(1,2)), 'T1':(F(1,3)*b_+e_-F(1,3)), 'T2':(e_-F(1,5)),
              'R':2*e_-1, 'A':e_}
        works=all(s>F(2,3) for s in sol.values())
        pred= e_ > max(1-b_/3, F(14,15))
        ok(works==pred, f"grid e={e_} b={b_}")
print(f"checks={checks} fails={fails}")
