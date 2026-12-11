# Round 52 (board _107 blockers 1+3, _109): MINIMAL standalone verifier. Reads ONLY the non-pickle export (export52.py);
# replays the exported sparse lambda directly (no solver state, no RREF/least squares, no implied upper boxes).
# Usage: verify52.py EXPORT.json.gz [expected_sha256]
# Asserts: (1) multiplier signs by sense ('<=' >=0, '>=' <=0, '=' free); (2) lambda.b == 0 exactly;
#          (3) column bounds are lb=0 with ub in {free, 0} (fixed-zero mask); (4) every LIVE column: r_j=(A^T lam)_j - mu_j >= 0;
#          (5) mr = min r over live NON-exact pi columns > 0; (6) exact columns carry a kill record and integer mu <= 0;
#          (7) a normalisation constraint sum_{pi} x = 1 exists (so some pi is positive).
# Conclusion for every x >= 0 with A x (sense) b:  sum mu_j x_j <= lam.b - sum r_j x_j <= -mr * (mass on live non-exact pi).
import sys,json,gzip,hashlib
from fractions import Fraction as Q
f=sys.argv[1]; h=hashlib.sha256(open(f,'rb').read()).hexdigest(); print('export sha256',h)
if len(sys.argv)>2: assert h==sys.argv[2], 'export hash mismatch'
X=json.load(gzip.open(f,'rt')); npi=X['meta']['n_pi']; cols=X['cols']; cons=X['cons']; lam={int(k):Q(v) for k,v in X['lam'].items()}
for c in cols: assert c[1] in (None,0)
live=[c[1] is None for c in cols]; mu=[Q(c[2]) for c in cols]; ex=[c[4] for c in cols]
for j,c in enumerate(cols):
    if j>=npi: assert mu[j]==0 and not ex[j]
    if ex[j]: assert c[5] is not None and mu[j].denominator==1 and mu[j]<=0, ('bad exact column',j)
at=[Q(0)]*len(cols); lb=Q(0); bysense={}
for k,r,sen,b,ent in cons:
    l=lam.get(k,Q(0)); bysense[sen]=bysense.get(sen,0)+(l!=0)
    if sen=='<=': assert l>=0, ('sign',k)
    elif sen=='>=': assert l<=0, ('sign',k)
    else: assert sen=='='
    if l:
        lb+=l*b
        for j,a in ent: at[j]+=l*Q(a)
assert set(lam)<=set(k for k,*_ in cons)
assert lb==0, ('lambda.b',lb)
mr=None; nl=0
for j in range(len(cols)):
    if not live[j]: continue
    nl+=1; r=at[j]-mu[j]; assert r>=0, ('negative live reduced cost',j,r)
    if j<npi and not ex[j]: mr=r if mr is None or r<mr else mr
assert mr is not None and mr>0
norm=[k for k,r,sen,b,ent in cons if sen=='=' and b==1 and sorted(j for j,_ in ent)==list(range(npi)) and all(Q(a)==1 for _,a in ent)]
assert norm, 'no normalisation constraint'
print('cons',len(cons),'nonzero lam by sense',bysense,'live cols',nl,'exact live',sum(1 for j in range(len(cols)) if live[j] and ex[j]))
print('lambda.b = 0 ; all live r >= 0 ; mr =',mr,'~',float(mr))
print('VERIFY52 PASS')
