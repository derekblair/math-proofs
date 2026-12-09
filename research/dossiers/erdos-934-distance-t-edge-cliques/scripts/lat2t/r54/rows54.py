# Round 54 (board _141 item 4): FRESH-PROCESS regeneration of every sparse row of the R52 pair LP from roster54's ordered
# column roster + profile contents only (no lp38/lp41 import/exec, no pickle reads), then an exact diff against r52c_lp.json.gz.
# Re-implements the lp41 configuration used for R52: LABELS=c6,e  HSPLIT=1  SP44=1  SPLIT=275989  (NB43, n4/n1, DEFECT, ROW61,
# ROW9048 all off). Row semantics follow LOG 38/41/43/44 (duality + normalisation; 7LP, 6fwd, 6rev, 3Bagg, S3agg_m1..5 >= 0;
# per group: sum_L y = 6 Lam, c6 two-sided, round-43 h neighbour rows, round-44 shared-path rows, c6=3 / c6=1 rows, e=0 R row;
# global 3B <= A2 <= 3B + A1/2; label symmetry).
# Usage: python3 rows54.py ROSTER_DIR   (reads r54_roster.json.gz, r54_profiles.json.gz; writes r54_rows_diff.json)
import sys, os, json, gzip, hashlib
from fractions import Fraction as Q
from math import comb
from itertools import product
D=sys.argv[1]; HERE=os.path.dirname(os.path.abspath(__file__)); LAT=os.path.dirname(HERE)
RO=json.load(gzip.open(os.path.join(D,'r54_roster.json.gz'))); PR=gzip.open(os.path.join(D,'r54_profiles.json.gz'),'rt').read().split('\n')
cols=[tuple(c) for c in RO['cols']]; n=len(cols); SPLIT={275989}
def prof(i):
    d=json.loads(PR[i]); d['types']=[(tuple(t),c) for t,c in d['types']]; return d
PP={i:prof(i) for i in sorted(set(i for i,h in cols))}
def tall(p): return [(t,c) for t,c in [((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+p['types'] if c]
def tc(p):
    c={}
    for t,m in tall(p): c[t[:3]]=c.get(t[:3],0)+m
    return c
CB={}
def cb(k,w):
    if (k,w) not in CB:
        v=[sum(comb(f,2) for f in fv) for fv in product((1,2,3),repeat=k) if sum(fv)==w]; CB[(k,w)]=(min(v),max(v))
    return CB[(k,w)]
def csum(p,wh): return sum(c*cb(t[0],t[2])[wh] for t,c in tall(p))
def R(c): return sum(m*(6-t[1])*(t[0]-3) for t,m in c.items())
def c7ub(p): return 9*p['e'] if p['cp3'] else p['e']+p['lam2']+p['lam2']//2
TCc=[tc(PP[i]) for i,h in cols]; Pc=[PP[i] for i,h in cols]; HH=[h for i,h in cols]
rows=[]   # (lo, hi, {col: Fraction})
def add(ent,lo,hi):
    d={}
    for c_,v in ent:
        v=Q(v)
        if v: d[c_]=d.get(c_,0)+v
    rows.append((lo,hi,{a:b for a,b in d.items() if b}))
INF=None
pairs=sorted({tuple(sorted([t,(t[1],t[0],t[2])])) for c in TCc for t in c if t[0]!=t[1]})
for t,u in pairs: add([(j,c.get(t,0)-c.get(u,0)) for j,c in enumerate(TCc)],0,0)
add([(j,1) for j in range(n)],1,1)
add([(j,4*c7ub(p)-R(c)) for j,(p,c) in enumerate(zip(Pc,TCc))],0,INF)
add([(j,4*(p['cp2']+3*p['cp3'])-csum(p,0)) for j,p in enumerate(Pc)],0,INF)
XH=[csum(p,1)+3*comb(p['e'],2)+comb(p['cp2']+p['cp3'],2)+comb(p['cp3'],2) for p in Pc]
add([(j,XH[j]-4*(p['cp2']+3*p['cp3'])) for j,p in enumerate(Pc)],0,INF)
add([(j,6*p['e']-(R(c) if p['e']==0 else 0)) for j,(p,c) in enumerate(zip(Pc,TCc))],0,INF)
for mp in range(1,6):
    add([(j,6*sum(m for t,m in c.items() if t[1]==mp)-(sum(m*(6-t[0]) for t,m in c.items() if t[1]==6-mp) if p['e']==0 else 0)) for j,(p,c) in enumerate(zip(Pc,TCc))],0,INF)
C6=[p['cp2']+3*p['cp3'] for p in Pc]; EE=[p['e'] for p in Pc]
LAB=[('P',i) if i in SPLIT else ('L',-1) for i,h in cols]
LAB=[(a,b,C6[j],EE[j],None,None,HH[j]) for j,(a,b) in enumerate(LAB)]
LSET=sorted(set(LAB),key=str); LI={L:k for k,L in enumerate(LSET)}; nL=len(LSET)
XL=[csum(p,0) for p in Pc]; RV=[R(c) for c in TCc]
groups={}
for j in range(n):
    e0=EE[j]==0; groups.setdefault((LI[LAB[j]],C6[j],XL[j],XH[j],e0,RV[j] if e0 else 0,0,0),[]).append(j)
G=list(groups); ngp=len(G); NV=n+ngp*nL
def y(g,L): return n+g*nL+L
for g,kk in enumerate(G):
    js=groups[kk]; la,c6g,xl,xh,e0,Rg,_,_=kk; hg=LSET[la][6]
    add([(y(g,L),1) for L in range(nL)]+[(j,-6) for j in js],0,0)
    c6y=[(y(g,L),LSET[L][2]) for L in range(nL) if LSET[L][2]]
    add(c6y+[(j,-(2*c6g+xl)) for j in js],0,INF); add(c6y+[(j,-(2*c6g+xh)) for j in js],'-inf',0)
    if c6g==2 and hg>=0:
        add([(y(g,L),1) for L in range(nL) if LSET[L][2]>=1]+[(j,-(4-hg)) for j in js],0,INF)
        if hg: add([(y(g,L),1) for L in range(nL) if LSET[L][2]>=2]+[(j,-hg) for j in js],0,INF)
    if c6g==2 and hg>=1:
        if hg==1: add([(y(g,L),1) for L in range(nL) if LSET[L][2]==2 and LSET[L][6] in (1,2)]+[(j,-1) for j in js],0,INF)
        else: add([(y(g,L),1) for L in range(nL) if LSET[L][2]==2 and LSET[L][6]==1]+[(y(g,L),2) for L in range(nL) if LSET[L][2]==3]+[(j,-2) for j in js],0,INF)
    if c6g==3: add([(y(g,L),1) for L in range(nL) if LSET[L][2]==2 and LSET[L][6]==2]+[(j,-3) for j in js],0,INF)
    if c6g==1: add([(y(g,L),1) for L in range(nL) if LSET[L][2]>=1]+[(j,-2) for j in js],0,INF)
    if e0: add([(y(g,L),LSET[L][3]) for L in range(nL) if LSET[L][3]]+[(j,-Rg) for j in js],0,0)
jA={h:[j for j in range(n) if Pc[j]['cp2']==2 and HH[j]==h] for h in (0,1,2)}; jB=[j for j in range(n) if Pc[j]['cp3']==1]
add([(j,1) for j in jA[2]]+[(j,-3) for j in jB],0,INF)
add([(j,-1) for j in jA[2]]+[(j,3) for j in jB]+[(j,Q(1,2)) for j in jA[1]],0,INF)
byl={}
for g,kk in enumerate(G): byl.setdefault(kk[0],[]).append(g)
for a in range(nL):
    for b in range(a+1,nL):
        ga=byl.get(a,[]); gb=byl.get(b,[])
        if ga or gb: add([(y(g,b),1) for g in ga]+[(y(g,a),-1) for g in gb],0,0)
# split into export senses
mine=[]
for r,(lo,hi,d) in enumerate(rows):
    if lo==hi: sen=[('=',lo)]
    else: sen=([('<=',hi)] if hi is not None else [])+([('>=',lo)] if lo!='-inf' else [])
    for s,b in sen: mine.append((r,s,int(b),tuple(sorted(d.items()))))
X=json.load(gzip.open(os.path.join(LAT,'r49/r52c_lp.json.gz')))
theirs=[]; expl0=0
for k,r,s,b,ent in X['cons']:
    expl0+=sum(1 for c_,v in ent if Q(v)==0)
    theirs.append((r,s,int(b),tuple(sorted((int(c_),Q(v)) for c_,v in ent if Q(v)!=0))))
diff=[k for k,(a,b) in enumerate(zip(mine,theirs)) if a!=b]
def ms(L): return sorted((s,b,e) for r,s,b,e in L)
out=dict(roster_sha=hashlib.sha256(open(os.path.join(D,'r54_roster.json.gz'),'rb').read()).hexdigest(),
         export_sha=hashlib.sha256(open(os.path.join(LAT,'r49/r52c_lp.json.gz'),'rb').read()).hexdigest(),
         n_pi=n,n_labels=nL,n_groups=ngp,NV_regen=NV,NV_r52=X['meta']['n_cols'],n_rows_regen=len(rows),n_cons_regen=len(mine),n_cons_r52=len(theirs),
         nnz_regen=sum(len(e) for *_,e in mine),nnz_r52=sum(len(e) for *_,e in theirs),explicit_zero_entries_r52=expl0,
         ordered_identical=(len(mine)==len(theirs) and not diff),n_ordered_diffs=len(diff)+abs(len(mine)-len(theirs)),first_diffs=diff[:20],
         multiset_identical=ms(mine)==ms(theirs),
         rows_digest_regen=hashlib.sha256(repr(mine).encode()).hexdigest())
json.dump(out,open(os.path.join(D,'r54_rows_diff.json'),'w'),indent=1)
print(json.dumps(out,indent=1))
