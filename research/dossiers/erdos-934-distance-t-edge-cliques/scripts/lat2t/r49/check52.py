# Round 52 (v): INDEPENDENT checker for the strictness certificate. Different code path from exactdual51/52:
# pure-Python Fractions/ints only (numpy is used only to unpickle arrays), its own row/box logic, and mu recomputed
# from the source pickles by provenance (not read from the dump's mu/muq).
# Usage: check52.py DUMP JSON
# Checks, for every point (pi,y) of the lp41 polytope {lo <= M x <= hi, bounds xb}:
#   sum_j mu_j pi_j  <=  B + sum_j max(0, mu_j - (M^T w)_j) u_j  =: UB   with u_j an implied upper bound on x_j, and
#   gamma = min over live non-kill pi columns of (M^T w)_j - mu_j.
# Then UB <= 0 and gamma > 0 give: sum pi mu <= -gamma * (pi-mass on non-kill columns).
import sys,json,pickle,hashlib,math
from fractions import Fraction as Q
dumpf,jf=sys.argv[1],sys.argv[2]
J=json.load(open(jf)); sha=hashlib.sha256(open(dumpf,'rb').read()).hexdigest()
assert sha==J['dump_sha256'], 'dump hash mismatch'
D=pickle.load(open(dumpf,'rb'))
n=int(D['n']); NV=int(D['NV']); nL=int(D['nL'])
Mc=D['M'].tocsc(); ip=[int(a) for a in Mc.indptr]; ri=[int(a) for a in Mc.indices]; dv=[float(a) for a in Mc.data]
for v in dv: assert 2*v==int(2*v), 'non-half-integer coefficient'
cv=[Q(int(2*v),2) for v in dv]
lo=[float(a) for a in D['lo']]; hi=[float(a) for a in D['hi']]; R=len(lo)
def fin(a): return not (math.isinf(a) or math.isnan(a))
for a in lo+hi:
    if fin(a): assert a==int(a)
W={int(k):Q(v) for k,v in J['w'].items()}
B=Q(0)
for k,w in W.items():
    if w>0: assert fin(hi[k]), 'positive w on a row with no upper bound'; B+=w*int(hi[k])
    elif w<0: assert fin(lo[k]), 'negative w on a row with no lower bound'; B+=w*int(lo[k])
# column bounds and implied boxes
xb=D['xb']; live=[]
for j,(l,h) in enumerate(xb):
    assert l==0 and (h is None or h==0), 'unexpected column bound'
    live.append(h is None)
# rows by column, to recognise the normalisation row and group rows
rows={}
for j in range(NV):
    for t in range(ip[j],ip[j+1]): rows.setdefault(ri[t],[]).append((j,cv[t]))
norm=[k for k,ent in rows.items() if lo[k]==hi[k]==1 and sorted(j for j,_ in ent)==list(range(n)) and all(c==1 for _,c in ent)]
assert norm, 'no normalisation row sum pi = 1'
gboxed=set()
for k,ent in rows.items():
    if not (lo[k]==hi[k]==0): continue
    ys=[j for j,c in ent if j>=n]; ps=[(j,c) for j,c in ent if j<n]
    if len(ys)!=nL: continue
    g=(ys[0]-n)//nL
    if sorted(ys)==list(range(n+g*nL,n+(g+1)*nL)) and all(c==1 for j,c in ent if j>=n) and all(c==-6 for _,c in ps): gboxed.add(g)
u=[0]*NV
for j in range(NV):
    if not live[j]: continue
    if j<n: u[j]=1                       # pi >= 0, sum pi = 1
    else:
        assert (j-n)//nL in gboxed, 'live y column without a group row'
        u[j]=6                           # y[g,.] >= 0 and sum_L y[g,L] = 6 Lam_g <= 6
# mu from sources, by provenance
P='/var/tmp/e934/'
M1=pickle.load(open(P+'r27_M1.pkl','rb')); HM=pickle.load(open(P+'r49_m1p0_482.pkl','rb'))
R38=pickle.load(open(P+'r38_mub.pkl','rb')); MP=pickle.load(open(P+'r42_mubpos.pkl','rb'))
NG={}
for f in ['r51_bulksnap1.fp.pkl','r51_chase.pkl']:
    G=pickle.load(open(P+f,'rb')); assert '__fp__' in G, f+' not fingerprinted'
    for i,v in G.items():
        if isinstance(i,int) and isinstance(v[0],(int,float)): NG[i]=min(NG.get(i,10**9),v[0])
import random
Pr=pickle.load(open(P+'r21_prof4.pkl','rb'))
s1=[i for i in range(len(Pr)) if M1[i]>=0]; random.Random(2).shuffle(s1)
_,s2=pickle.load(open(P+'r23_s2e15.pkl','rb')); s3=pickle.load(open(P+'r24_s2f15.pkl','rb'))
KILLED={s1[j] for j,st in s2 if st=='killed'}|{s1[j] for j,st in s3 if st=='killed'}
idx=[int(a) for a in D['idx']]; hh=[int(a) for a in D['hh']]; prov=D['prov']
mu=[Q(0)]*NV; kill=[False]*NV; cnt={}
for j in range(n):
    i=idx[j]; pv=prov[j]; cnt[pv]=cnt.get(pv,0)+1
    if pv=='M1': mu[j]=Q(M1[i])
    elif pv=='HMUB': mu[j]=Q(HM[(i,hh[j])])
    elif pv=='KILL0': assert i in KILLED; mu[j]=Q(0); kill[j]=True
    elif pv=='R38': assert i in KILLED; mu[j]=Q(int(R38[i])); kill[j]=True
    elif pv=='MUBNEG': s=NG[i]; assert s==int(s); mu[j]=Q(int(s)); kill[j]=True
    elif pv=='MUBPOS': t=MP[i][0]; assert t==int(t); mu[j]=Q(int(t))   # kill-based but positive: treated as non-exact
    else: raise SystemExit('unknown provenance '+pv)
    if kill[j]: assert mu[j]<=0
# reduced slacks s_j = (M^T w)_j - mu_j
pen=Q(0); gam=None; nlive=0
for j in range(NV):
    if not live[j]: continue
    nlive+=1
    a=sum((W[ri[t]]*cv[t] for t in range(ip[j],ip[j+1]) if ri[t] in W),Q(0))
    s=a-mu[j]
    if s<0: pen+=(-s)*u[j]
    if j<n and not kill[j]: gam=s if gam is None or s<gam else gam
UB=B+pen
print('provenance',cnt); print('live columns',nlive,'normalisation rows',len(norm),'boxed groups',len(gboxed))
print('B =',B,' penalty =',pen,' UB =',UB,' gamma =',gam,'~',float(gam))
ok=UB<=0 and gam>0
print('CHECK52', 'PASS: sum pi mu <= -gamma*(mass on non-kill columns), with UB<=0 exactly' if ok else 'FAIL')
