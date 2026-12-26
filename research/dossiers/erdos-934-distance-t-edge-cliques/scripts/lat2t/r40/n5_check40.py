# Round 40 (Brian, board c03248eb _14): independent check that N5(v) = empty, which the Step 3/4 rows (D4, D1) need together
# with e(v) = 0.  Two parts, fractions only, no use of the 508 list or any margin filter:
# (a) PER-ROOT LEMMA (R10.2.3, re-derived): if x in N_{>=5}(v), its 6 neighbours z_1..z_6 are distinct N4 vertices with
#     k(z)=6 (clique rule F2: an edge xz with d(v,x)>=5 needs k(x)+k(z) >= 6 and k(x)=0), m(z) <= 5 (z has the N_{>=5}
#     neighbour x), w(z) >= k(z) = 6 and w(z) <= 3 m(z) (p3 <= 3).  Deficit identity (Lemma R8.2a, H=G):
#     delta = L3 + sum_{N4} c(k,m,w) + S_F2 with every term >= 0 (c >= 0 checked here for all types; S_F2 >= 0 since F2 forbids
#     N5-N5 edges and an N5-N4 edge costs y_0 + y_6 - 1 = 0), and sum_{N4}(w-m) = 4cp2 + 6cp3 - lam2.
#     So delta >= L3 + sum_i c(6,m_i,w_i) subject to sum_i (w_i - m_i) <= 4cp2+6cp3-lam2.  We check this exceeds delta = 12 for
#     EVERY N3 configuration (cp2,cp3,e,lam2) with L3 <= 12 (exhaustive), hence N5(v) = empty at EVERY root.
# (b) ROSTER BOOKKEEPING over the full pre-margin roster (276,472 profiles): every profile, in particular every e=0 profile, has
#     |N4| = 246 + C3 = 433 - (1+6+30+|N3|) with |N3| = 150 - C3, i.e. |N5| = 0, and sum m = 750 - 6C3 - 2e.
import pickle, itertools
from fractions import Fraction as F
Y=[F(0),F(1,10),F(1,4),F(1,2),F(3,4),F(9,10),F(1)]
def c(k,m,w): return F(w,2)+F(5,8)*(w-m)-Y[k]*(6-m)
assert all(c(k,m,w)>=0 for k in range(1,7) for m in range(1,7) for w in range(max(k,m),3*m+1)), 'c >= 0 fails'
delta=12; worst=None; ncfg=0
opts=[(m,w) for m in range(1,6) for w in range(6,3*m+1)]          # k=6, m<=5, 6<=w<=3m
for cp3 in (0,1):
  for cp2 in range(0,5):
    for e in range(0,7):
      for lam2 in range(0,2*e+1):
        L3=F(9,2)*cp2+F(45,4)*cp3+2*e+F(9,8)*lam2
        if L3>delta: continue
        ncfg+=1; budget=4*cp2+6*cp3-lam2
        best=None
        for combo in itertools.combinations_with_replacement(opts,6):
            if sum(w-m for m,w in combo)>budget: continue
            s=sum(c(6,m,w) for m,w in combo)
            if best is None or s<best: best=s
        tot=None if best is None else L3+best
        if tot is not None and (worst is None or tot<worst[0]): worst=(tot,(cp2,cp3,e,lam2))
        assert tot is None or tot>delta, ('N5 possible at',cp2,cp3,e,lam2,tot)
print("(a) N3 configs with L3<=12 checked:",ncfg,"; min over configs of L3+S4 with an N5 vertex:",worst,"> 12  => N5(v)=empty at every root")
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); bad=0; ne0=0
for p in P:
    T=[(t,cc) for t,cc in [((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+[(tuple(t),cc) for t,cc in p['types']] if cc]
    C3=p['cp2']+2*p['cp3']; N4=sum(cc for t,cc in T); Sm=sum(cc*t[1] for t,cc in T)
    ne0+=(p['e']==0)
    if not (433-(1+6+30+(150-C3))-N4==0 and Sm==750-6*C3-2*p['e']): bad+=1
print("(b) roster profiles",len(P),"e=0 profiles",ne0,"with |N5| != 0 or Sum m mismatch:",bad)
