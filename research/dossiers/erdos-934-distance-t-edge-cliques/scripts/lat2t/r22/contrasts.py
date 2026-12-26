# Round 22 (my own derivation): exact linear contrast constraints on the per-branch vector B (girth 6, root v).
# Branch identity, for each i:
#   A_i + ex2_i + (n4 - B_i) + ex4_i + n3good(i) + bad3_i + oth_i + loss_i = 125.
# For zero-sum w this gives:
#   sum_i w_i (B_i - A_i - ex2_i) = sum_i w_i (n3good + bad3 + ex4 + oth + loss)_i.
# K_r count: 3(|U_r| - |W_r|) = (T(U_r) - rho(U_r)) - (T(W_r) - rho(W_r)), with rho_x = 3 - m_x. Hence
#   sum_i w_i n3good(i) = (1/3) sum over good x of w(S(x)) (T_x - rho_x).
# A good-bad3 edge xy has S(x) = S(y)^c, so it contributes -(1/3) w(S(y)). Charged to y, a bad k = 3 vertex adds
#   sum_i w_i f_y(i) - (1/3) w(S(y)) e_good(y), with 0 <= e_good(y) <= q_y.
# Good-to-(k >= 4) edges contribute (1/3) w(S(x)) each: at most G4 * max|w(S)|/3 in absolute value,
#   with G4 <= e34 + e35 + e36.
# rho terms: at most R * max|w(S)|/3.  loss: 0 <= loss_i <= C3 + e and sum loss = 2cp2 + 6cp3 + 2e + lam2.
# ex4 (k = 4, non-0-1): sum w_i (f_i - 1) over S. oth (k = 1, 5, 6): sum w_i f_i over S.
# (No coupling between bad-k3 edges and E3_4 is used: an edge between two bad vertices consumes neither budget.)
# All ranges are taken over every S and every ordered f, so they hold for any placement.
import itertools
from fractions import Fraction as F
def fvecs(k,w,fmax): return [f for f in itertools.product(range(1,fmax+1),repeat=k) if sum(f)==w]
def rng_type(t,wv,fmax):
    k,m,w,md=t; q=6-m; lo=hi=None
    for S in itertools.combinations(range(6),k):
        wS=sum(wv[i] for i in S)
        for f in fvecs(k,w,fmax):
            base=sum(wv[i]*f[j] for j,i in enumerate(S))
            if k==3 and w!=3:
                vals=[base-F(wS*eg,3) for eg in (0,q)]
            elif k==4: vals=[base-wS]          # ex4 only; the 0-1 part of V4 is in B
            elif k==2: vals=[0]                # V2 is exact on the left-hand side
            elif k==3: vals=[0]                # good: handled via the T and rho terms
            else: vals=[base]
            for v in vals:
                lo=v if lo is None or v<lo else lo; hi=v if hi is None or v>hi else hi
    return lo,hi
def loss_rng(wv,cap,tot):
    def ext(sign):
        order=sorted(range(6),key=lambda i:-sign*wv[i]); rem=tot; s=0
        for i in order:
            x=min(cap,rem); s+=wv[i]*x; rem-=x
        return s
    return ext(-1),ext(1)
def contrast_ranges(p,fmax):
    E=p['E']; cp2,cp3,e,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']; C3=cp2+2*cp3
    G4=E.get((3,4),0)+E.get((3,5),0)+E.get((3,6),0)
    R=sum((3-t[1])*n for t,n in p['types'] if t[0]==3 and t[2]==3)
    W=[]
    for Q in itertools.combinations(range(6),2): W.append(tuple(2 if i in Q else -1 for i in range(6)))
    for i in range(6): W.append(tuple(5 if j==i else -1 for j in range(6)))
    out=[]
    for wv in W:
        mx=max(abs(sum(wv[i] for i in S)) for S in itertools.combinations(range(6),3))
        lo=-F(mx*(G4+R),3); hi=F(mx*(G4+R),3)
        l0,h0=loss_rng(wv,C3+e,2*cp2+6*cp3+2*e+lam2); lo+=l0; hi+=h0
        if p['n111']: lo+=p['n111']*min(wv); hi+=p['n111']*max(wv)
        for t,n in p['types']:
            a,b=rng_type(t,wv,fmax); lo+=n*a; hi+=n*b
        out.append((wv,lo,hi))
    return out
def check(B,A,ex2,cr):
    for wv,lo,hi in cr:
        s=sum(wv[i]*(B[i]-A[i]-ex2[i]) for i in range(6))
        if s<lo or s>hi: return False
    return True
