# Round 23 (my own derivation; see notes/BALANCE_23.md): branch-balance constraints for girth-6 Stage 2.
#
# Branch identity at root v, for every branch i:
#   sum_x f_x(i) = 125 - loss_i.
# Write f_x(i) = 1[i in S(x)] + (f_x(i) - 1)^+ and put E_i := sum over x in N_4 of (f_x(i) - 1)^+. Then
#   A_i + (n4 - B_i) + n3good(i) + bad3ind(i) + othind(i) + E_i + loss_i = 125,
# where:
#   A_i = #{k = 2 vertices with i in S};  B_i = sum_{Q containing i} b_Q (V_4 indexed by the complement pair);
#   bad3ind(i) = #{bad k = 3 (w > 3) with i in S};  othind(i) = #{k in {1,5,6} with i in S}.
#
# Proved caps:
#   (C1) 0 <= E_i <= Cmax and sum_i E_i = X_ov. By Lemma 22.1, f_x^{(v)}(u_i) = p3^{(u_i)}(x), so
#        E_i = sum (p3^{(u_i)}(x) - 1)^+ <= C3(u_i) <= Cmax.
#   (C2) 0 <= loss_i <= C3 + e and sum_i loss_i = 2cp2 + 6cp3 + 2e + lam2.
#   (C3) The spread of n3good(i) is at most D3 = floor((T + R)/3) (the K_r class count).
#   (C4) Totals: sum bad3ind = 3 n3bad, each coordinate <= n3bad; sum othind = n1 + 5 n5 + 6 n6, each <= n1 + n5 + n6.
# So B_i - A_i - X_i lies in [M, M + D3] for an integer M, with X_i = E_i + loss_i + bad3ind_i + othind_i.
# Here X_i is in [0, capX], with capX = Cmax + (C3 + e) + n3bad + (n1 + n5 + n6), and sum_i X_i = Xtot is fixed.
# Summing over i: 2 n4 - 2 n2 - Xtot lies in [6M, 6M + 6 D3]. This pins M.
# Exact leaf test: for some admissible M, the intervals [max(0, z_i - M - D3), min(capX, z_i - M)] (z = B - A)
# admit integers X_i with sum exactly Xtot.
import itertools
from fractions import Fraction as F
def bal_params(p,fmax,Cmax):
    E=p['E']; cp2,cp3,e,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']; C3=cp2+2*cp3
    n1=p['n111']; n5=n6=n3bad=0; R=0; Q3b=0; Xov=0; n2=p['n222']; n4=0
    for t,n in p['types']:
        k,m,w,md=t; Xov+=n*(w-k)
        if k==1: n1+=n
        elif k==2: n2+=n
        elif k==3:
            if w==3: R+=n*(3-m)
            else: n3bad+=n; Q3b+=n*(6-m)
        elif k==4: n4+=n
        elif k==5: n5+=n
        else: n6+=n
    T=E.get((3,4),0)+E.get((3,5),0)+E.get((3,6),0)+Q3b
    Lsum=2*cp2+6*cp3+2*e+lam2
    return dict(D3=(T+R)//3,capX=Cmax+C3+e+n3bad+n1+n5+n6,Xtot=Xov+Lsum+3*n3bad+n1+5*n5+6*n6,
                n2=n2,n4=n4,Xov=Xov,Lsum=Lsum,Lcap=C3+e,n1=n1,n5=n5,n6=n6,n3bad=n3bad,G4=E.get((3,4),0)+E.get((3,5),0)+E.get((3,6),0),R=R)
def Mrange(bp):
    s=2*bp['n4']-2*bp['n2']-bp['Xtot']; D=bp['D3']
    # 6M <= s <= 6M + 6D, so ceil((s - 6D)/6) <= M <= floor(s/6)
    return range(-((-(s-6*D))//6), s//6+1)
def partial_ok(zfix,bp,M):
    # Prefix test: the fixed coordinates' X-intervals are nonempty and the total stays reachable.
    D=bp['D3']; cap=bp['capX']; X=bp['Xtot']
    lo=[max(0,zi-M-D) for zi in zfix]; hi=[min(cap,zi-M) for zi in zfix]
    if any(l>h for l,h in zip(lo,hi)): return False
    return sum(lo)<=X<=sum(hi)+cap*(6-len(zfix))
def leaf_ok(z,bp,Ms=None):
    D=bp['D3']; cap=bp['capX']; X=bp['Xtot']
    for M in (Ms if Ms is not None else Mrange(bp)):
        lo=[max(0,zi-M-D) for zi in z]; hi=[min(cap,zi-M) for zi in z]
        if all(l<=h for l,h in zip(lo,hi)) and sum(lo)<=X<=sum(hi): return True
    return False
def windows(A,bp,M):
    # Per-coordinate window for B_i, given M: B_i - A_i is in [M, M + D3 + capX].
    return [A[i]+M for i in range(6)],[A[i]+M+bp['D3']+bp['capX'] for i in range(6)]
# Exact contrasts with the (C1) cap (my round-22 derivation, now with the excess pooled into E):
#   sum_i w_i (B_i - A_i) = sum_i w_i (n3good + bad3ind + othind + E + loss)_i,
#   sum_i w_i n3good(i) + (good-bad3 edge part) = (1/3) sum_good w(S)(T_x - rho_x) - ...
#   This gives [-(G4 + R) mx/3, +(G4 + R) mx/3] plus, per bad k = 3 vertex y, w(S)(1 - eg/3) with eg in [0, q_y].
def greedy(wv,cap,tot,sign):
    order=sorted(range(6),key=lambda i:-sign*wv[i]); rem=tot; s=0
    for i in order:
        x=min(cap,rem); s+=wv[i]*x; rem-=x
    assert rem==0 or cap*6<tot
    return s
def contrast_ranges(p,bp):
    W=[tuple(2 if i in Q else -1 for i in range(6)) for Q in itertools.combinations(range(6),2)]
    W+=[tuple(5 if j==i else -1 for j in range(6)) for i in range(6)]
    out=[]
    for wv in W:
        mx=max(abs(sum(wv[i] for i in S)) for S in itertools.combinations(range(6),3))
        lo=-F(mx*(bp['G4']+bp['R']),3); hi=-lo
        lo+=greedy(wv,bp['Lcap'],bp['Lsum'],-1); hi+=greedy(wv,bp['Lcap'],bp['Lsum'],1)
        Ec=min(p['_Cmax'],bp['Xov'])
        lo+=greedy(wv,Ec,bp['Xov'],-1); hi+=greedy(wv,Ec,bp['Xov'],1)
        lo+=bp['n1']*min(wv); hi+=bp['n1']*max(wv)
        lo+=bp['n5']*min(-x for x in wv); hi+=bp['n5']*max(-x for x in wv)
        for t,n in p['types']:
            k,m,w,md=t
            if k==3 and w!=3:
                q=6-m; vals=[F(sum(wv[i] for i in S))*(1-F(eg,3)) for S in itertools.combinations(range(6),3) for eg in range(q+1)]
                lo+=n*min(vals); hi+=n*max(vals)
        out.append((wv,lo,hi))
    return out
def contrasts_ok(z,cr):
    for wv,lo,hi in cr:
        s=sum(wv[i]*z[i] for i in range(6))
        if s<lo or s>hi: return False
    return True
