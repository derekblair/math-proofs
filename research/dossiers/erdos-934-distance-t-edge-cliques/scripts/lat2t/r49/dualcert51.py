# Round 51: rational weak-duality certificate for an lp41 dump (max mu.pi  <=>  min c.x, c = -mu on pi, 0 on y).
#   For any duals (l_eq free, l_ub <= 0, clamped), and implied boxes 0 <= x_j <= u_j:
#     c.x >= l_eq.b_eq + l_ub.b_ub + sum_j min(0, r_j) u_j,   r = c - A_eq^T l_eq - A_ub^T l_ub    (all in Fractions)
#   u_j = 0 for fixed-0 columns, 1 for pi (normalisation row sum pi = 1 is checked), 6 for y[g,L] (row sum_L y = 6 sum_g pi checked).
#   mu is replaced by mu_up = Fraction(mu_float) + SLACK (covers float rounding of the exact Fraction margins).
# Prints an exact rational upper bound UB on max sum pi mu.
import sys,pickle,numpy as np
from fractions import Fraction as Fr
D=pickle.load(open(sys.argv[1],'rb')); SL=Fr(1,10**9)
M=D['M']; lo,hi=D['lo'],D['hi']; eq,ub_,lb_=D['eq'],D['ub_'],D['lb_']; n,NV,nL=D['n'],D['NV'],D['nL']
yeq=D['yeq']; yub=np.minimum(D['yub'],0.0)
nub=int(ub_.sum())
# rows of the dual: eq rows (free), then [ub rows (<= hi) ; lb rows as -M <= -lo], multipliers <= 0
Me=M[eq].tocsr(); Mu=M[ub_].tocsr(); Ml=M[lb_].tocsr()
DEN=int(__import__('os').environ.get('DEN','0'))
R=(lambda v: Fr(float(v)).limit_denominator(DEN)) if DEN else (lambda v: Fr(float(v)))
le=[R(v) for v in yeq]; lu=[min(Fr(0),R(v)) for v in yub[:nub]]; ll=[min(Fr(0),R(v)) for v in yub[nub:]]
mu=D['mu']; xb=D['xb']
c=[Fr(0)]*NV
ST=D['strict']; nex=0
for j in range(n):
    m=float(mu[j])
    if ST[j] and m==round(m) and m<=0: c[j]=-Fr(int(round(m))); nex+=1     # kill-based mu = -s, s an integer: exact
    else: c[j]=-(Fr(m)+SL*max(1,abs(Fr(m))))                              # stage-1/positive values: pad upward by relative SL
print('exact integer kill-based mu columns',nex,'; padded',n-nex,'with relative slack',float(SL),flush=True)
# implied boxes, with checks
nr=[k for k in range(Me.shape[0]) if lo[eq][k]==1.0]
norm=None
for k in nr:
    row=Me.getrow(k)
    if set(row.indices)==set(range(n)) and all(v==1.0 for v in row.data): norm=k
assert norm is not None, 'normalisation row not found'
u=[0 if xb[j]==(0,0) else (1 if j<n else 6) for j in range(NV)]
gr=0; GR={}
Mec=Me.tocsr(); loe=lo[eq]
for k in range(Mec.shape[0]):
    if loe[k]!=0.0: continue
    ix=Mec.indices[Mec.indptr[k]:Mec.indptr[k+1]]; dv=Mec.data[Mec.indptr[k]:Mec.indptr[k+1]]
    ys=[i for i in ix if i>=n]
    if len(ys)!=nL: continue
    g=(min(ys)-n)//nL
    if set(ys)==set(range(n+g*nL,n+(g+1)*nL)) and all((v==1.0) if i>=n else (v==-6.0) for i,v in zip(ix,dv)):
        GR[g]=set(i for i in ix if i<n)
for g,js in enumerate(D['groups']):
    cols=range(n+g*nL,n+(g+1)*nL)
    if GR.get(g)==set(js): gr+=1
    else: assert all(u[j]==0 for j in cols), 'group row missing for g=%d'%g
print('implied boxes checked: normalisation row',norm,'group rows',gr,'of',len(D['groups']),flush=True)
def acc(Mx,lam,r):
    Mx=Mx.tocoo()
    for a,b,v in zip(Mx.row,Mx.col,Mx.data):
        if lam[a]: r[b]-=lam[a]*Fr(float(v))
r=list(c); acc(Me,le,r); acc(Mu,lu,r)
Mlc=Ml.tocoo()
for a,b,v in zip(Mlc.row,Mlc.col,Mlc.data):
    if ll[a]: r[b]+=ll[a]*Fr(float(v))      # rows -Ml x <= -lo
bnd=sum(l*Fr(float(b)) for l,b in zip(le,lo[eq]))+sum(l*Fr(float(b)) for l,b in zip(lu,hi[ub_]))+sum(l*Fr(-float(b)) for l,b in zip(ll,lo[lb_]))
pen=sum(min(Fr(0),r[j])*u[j] for j in range(NV))
LB=bnd+pen; UB=-LB
print('exact: dual part',float(bnd),'box penalty',float(pen),'=> max sum pi mu <=',float(UB),' (rational, sign',(UB>0)-(UB<0),')')
print('numerical LP optimum',D['obj'])
pad=[j for j in range(n) if u[j] and not (ST[j] and float(mu[j])==round(float(mu[j])) and float(mu[j])<=0)]
mr=min(r[j] for j in pad) if pad else None
print('padded live columns',len(pad),'; min exact reduced cost on them',float(mr) if pad else None,'(>0 => sum pi mu <= -minr * mass on them)')
neg=sorted([(float(r[j]*u[j]),j) for j in range(NV) if r[j]<0 and u[j]])[:8]
print('most negative reduced-cost terms (col, r*u, mu, strict):',[(j,v,float(mu[j]) if j<n else None,bool(ST[j]) if j<n else None) for v,j in neg])
pickle.dump(dict(UB=UB,minr_pad=mr if pad else None,file=sys.argv[1]),open(sys.argv[1]+'.cert','wb'))
