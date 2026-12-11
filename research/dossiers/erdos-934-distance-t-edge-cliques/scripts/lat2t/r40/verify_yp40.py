# Round 40: fractions-only verifier for per-root pair kills (empty Y_p). No numpy/scipy; re-derives everything from the raw
# profile roster (/var/tmp/e934/r21_prof4.pkl, all 276,472 enumerated k=4 profiles) with its own code (no import of lp38/cg39).
# Label of a profile q: (c6, e, n_{m=4}, n_{m=1}); the label set is that of the WHOLE roster (no exclusion), so the kill does
# not depend on which neighbour profiles were excluded upstream.
# Rows of Y_p (per root v with profile p, y_L = number of neighbours u of v with label L):
#   sum y = 6;  sum c6(L) y_L in [2c6(p)+Xlo(p), 2c6(p)+Xhi(p)]  (Thm 3A / 6rev);
#   e(p)=0: sum e(L) y_L = R(p) (Thm 3B);  sum n4(L) y_L >= D4(p), sum n1(L) y_L >= D1(p)  (Step 3, needs e(v)=0, N5(v)=empty).
# A certificate (lam free on equalities, mu >= 0 on <= rows) proves emptiness iff A^T(lam,mu) >= 0 columnwise and b.(lam,mu) < 0.
import sys, json, pickle, itertools
from fractions import Fraction as Fr
from math import comb
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
def types(p): return [(t,c) for t,c in [((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+[(tuple(t),c) for t,c in p['types']] if c]
def label(p):
    T=types(p); return (p['cp2']+3*p['cp3'],p['e'],sum(c for t,c in T if t[1]==4),sum(c for t,c in T if t[1]==1))
def c2range(k,w):
    v=[sum(comb(f,2) for f in fv) for fv in itertools.product((1,2,3),repeat=k) if sum(fv)==w]; return min(v),max(v)
def rowsdata(p):
    T=types(p); c6=p['cp2']+3*p['cp3']
    Xlo=sum(c*c2range(t[0],t[2])[0] for t,c in T)
    Xhi=sum(c*c2range(t[0],t[2])[1] for t,c in T)+3*comb(p['e'],2)+comb(p['cp2']+p['cp3'],2)+comb(p['cp3'],2)
    R=sum(c*(6-t[1])*(t[0]-3) for t,c in T)
    D4=sum(c*(6-t[0]) for t,c in T if t[1]==2); D1=sum(c*(6-t[0]) for t,c in T if t[1]==5)
    return c6,Xlo,Xhi,R,D4,D1
def check(i,lam,mu):
    p=P[i]; c6,Xlo,Xhi,R,D4,D1=rowsdata(p); labs=sorted({label(q) for q in P})
    e0=(p['e']==0)
    # equality rows: [sum y = 6] (+ [sum e y = R] if e0); <= rows: [c6 y <= 2c6+Xhi], [-c6 y <= -(2c6+Xlo)] (+ [-n4 y <= -D4], [-n1 y <= -D1])
    eqc=[lambda L:1]+([lambda L:L[1]] if e0 else []); eqb=[6]+([R] if e0 else [])
    ubc=[lambda L:L[0],lambda L:-L[0]]+([lambda L:-L[2],lambda L:-L[3]] if e0 else []); ubb=[2*c6+Xhi,-(2*c6+Xlo)]+([-D4,-D1] if e0 else [])
    lam=[Fr(x) for x in lam]; mu=[Fr(x) for x in mu]
    if len(lam)!=len(eqc) or len(mu)!=len(ubc) or any(m<0 for m in mu): return False,'shape/sign'
    for L in labs:
        if sum(l*f(L) for l,f in zip(lam,eqc))+sum(m*f(L) for m,f in zip(mu,ubc))<0: return False,'column %s'%(L,)
    rhs=sum(l*b for l,b in zip(lam,eqb))+sum(m*b for m,b in zip(mu,ubb))
    return (rhs<0),'rhs %s'%rhs
if __name__=="__main__":
    D=json.load(open(sys.argv[1])); ok=0; n=0
    for k in D['kills']:
        for i in k['ids']:
            n+=1; r,msg=check(i,k['lam'],k['mu']); ok+=r
            print(i,'KILL-OK' if r else 'FAIL',msg,'labels',len({label(q) for q in P}) if n==1 else '', 'lam',k['lam'],'mu',k['mu'])
    print("verified %d/%d"%(ok,n)); sys.exit(0 if ok==n else 1)
