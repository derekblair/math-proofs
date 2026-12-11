# Round 48, Lemma 48.1: P0-projected eps^(1) and eps^(2,base) (on top of Lemmas 47.1/47.2 for eps^(3,base)).
# Same Minkowski step as 47.2: ||P0 sym eps|| <= sum over pieces of ||P0 sym piece||, any decomposition into pieces.
#  eps^(1): a sum of signed unit ordered entries E_ij with total l1 mass <= Pi1; ||P0 sym E_ij||^2 = p0norm2(d=1/2 on {i,j})
#           = 3/10, so ||P0 sym eps^(1)|| <= sqrt(3/10) * Pi1.
#  eps^(2,base): charge each entry (i,j) (z in branch j at distance 3 from u_i, |base| <= 2) to one lateral edge zt with
#           t in branch i.  A p=1/p=1 edge carries entries (i,j),(j,i): sym = one pair, |d| <= 2 -> sqrt(6/5)*2 (was 2 sqrt2).
#           An anchor-lateral edge (anchor z on {a,b}, t in branch c not in {a,b}) carries (c,a),(c,b),(a,c),(b,c): sym = pairs
#           {a,c},{b,c}, |d| <= 2 each -> max p0norm2 = 12 (d = 2,-2) -> sqrt12 (was 4).
#  So n2 -> 2 sqrt(6/5) (e - lam2) + sqrt12 lam2,  n1 -> sqrt(3/10) n1,  n3 as hmub47p0, n4 (eps_ex) unchanged.
import sys,pickle,itertools
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22'); sys.path.insert(0,'../r47')
from fractions import Fraction as F
import g6_stage1 as S1
from g6_stage1 import evalp, K6of, sqlo, sqhi, Xov, X3min, Pi1
from stage1_beta import Nge4
from hmub47p0 import p0, N3P0
def mx12():
    best=0
    for d1 in range(-2,3):
        for d2 in range(-2,3): best=max(best,p0({(0,2):d1,(1,2):d2}))
    return best
assert p0({(0,1):1,(1,2):1,(0,2):1})==F(9,5)
assert mx12()==12 and p0({(0,1):F(1,2)})==F(3,10) and p0({(0,1):2})==F(24,5)
def Neps48(p,Cmax,h):
    cp2,cp3,e,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']; C3=cp2+2*cp3
    n1=F(Pi1(cp2,e,lam2)) if cp3==0 else F(0)
    n1=sqhi(F(3,10)*n1*n1)
    n2=(e-lam2)*sqhi(F(24,5))+lam2*sqhi(12) if cp2==1 else e*sqhi(F(24,5))
    if cp3==0 and cp2==2: n3=N3P0[h]
    elif cp3==0 and cp2==1: n3=abs(2-lam2)*sqhi(F(6,5))
    elif cp3: assert e==0; n3=sqhi(F(9,5))   # board _89: p3=3 anchor, e=0 -> d=1 on the triangle {ab,bc,ac}: p0norm2 = 9/5
    else: n3=F(0)
    X=Xov(p); q,r=divmod(X,Cmax)
    n4=F(0) if X==0 else (C3+e+lam2)*sqhi(q*Cmax*Cmax+r*r)
    return n1+n2+n3+n4
if __name__=="__main__":
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
    kp,a2,a3,beta=4,40,240,15; fmax=3; Cmax=2
    ev=[evalp(p,fmax) for p in P]; K6,_=K6of(P,ev,kp,Cmax); N=Nge4(P)
    out={}; worse=0; lower=0
    for i,(p,x) in enumerate(zip(P,ev)):
        hs=(0,1,2) if p['cp2']==2 else (-1,)
        for h in hs:
            old=S1.Neps(p,Cmax); new=Neps48(p,Cmax,h)
            assert new<=old
            if new==old and p['cp2']!=2: continue
            lhs=x['U']+4*K6*x['c6']+4*a2*p['cp2']+3*a3*p['cp3']-a2*Xov(p)-(a3-2*a2)*X3min(p)+F(2*N,6)*beta*x['c6']
            lo=sqlo(x['LB0'])-x['Ebad']-new; rhs=lo*lo if lo>0 else F(0); out[(i,h)]=lhs-rhs
            worse+=out[(i,h)]>M1[i]; lower+=out[(i,h)]<M1[i]
    pickle.dump(out,open('/var/tmp/e934/r48_m1p0all.pkl','wb'))
    print("K6",K6,"N",N,"columns",len(out),"lowered",lower,"above M1 (must be 0)",worse)
    for i in (275989,268789,245665,220384,131455,132466):
        print(i,{h:round(float(v),2) for (j,h),v in out.items() if j==i},"M1",round(float(M1[i]),2))
