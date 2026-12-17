# Round 52 (board _107 (b), _109): hash-pinned NON-PICKLE sparse export of an lp41 dump plus its exact dual.
# Usage: export52.py DUMP DUAL_JSON OUT.json.gz
# Format (gzip JSON, one object):
#   meta: dump_sha256, inputs {path: sha256}, rebuild command, conventions
#   cols: [[j, ub, mu, prov, exact, krec, profile i, h]]  (y columns: [j, ub, '0', 'y', false, null])   lb = 0 for every column; ub is null (free above) or 0 (fixed-zero mask);
#         mu = exact rational string (0 for y columns); exact = recorded kill-based column (strict); krec = kill record or null
#   cons: [[k, row, sense, rhs, [[col, coef], ...]]]   sense in "<=", ">=", "=" (two-sided rows split; ">=" = inverted lower rows)
#   lam:  {k: rational}   max-form multipliers: claim  mu_j <= sum_k lam_k A_kj  on every live column;
#         sign rule: "<=" lam >= 0, ">=" lam <= 0, "=" free.
import sys,json,gzip,pickle,hashlib,math,os
from fractions import Fraction as Q
dump,dj,out=sys.argv[1:4]
D=pickle.load(open(dump,'rb')); J=json.load(open(dj))
sha=hashlib.sha256(open(dump,'rb').read()).hexdigest(); assert sha==J['dump_sha256']
n,NV=int(D['n']),int(D['NV']); M=D['M'].tocsr()
lo=[float(a) for a in D['lo']]; hi=[float(a) for a in D['hi']]
def q(v): 
    f=float(v); assert 2*f==int(2*f); return str(Q(int(2*f),2))
cons=[]; cid={}
for r in range(M.shape[0]):
    ent=[[int(c),q(v)] for c,v in zip(M.indices[M.indptr[r]:M.indptr[r+1]],M.data[M.indptr[r]:M.indptr[r+1]])]
    fl,fh=not math.isinf(lo[r]),not math.isinf(hi[r])
    if fl and fh and lo[r]==hi[r]: sen=[('=',lo[r])]
    else: sen=([('<=',hi[r])] if fh else [])+([('>=',lo[r])] if fl else [])
    for s_,b in sen:
        assert b==int(b); k=len(cons); cons.append([k,r,s_,int(b),ent]); cid[(r,s_)]=k
lam={}
for r,w in J['w'].items():
    r=int(r); w=Q(w)
    k=cid.get((r,'=')) if (r,'=') in cid else (cid[(r,'<=')] if w>0 else cid[(r,'>=')])
    lam[str(k)]=str(w)
cols=[]
for j in range(NV):
    ub=D['xb'][j][1]; assert D['xb'][j][0]==0 and ub in (None,0)
    if j<n: cols.append([j,ub,str(D['muq'][j]),D['prov'][j],bool(D['exact'][j]),D['krec'][j],int(D['idx'][j]),int(D['hh'][j])])
    else: cols.append([j,ub,'0','y',False,None])
INP=['/var/tmp/e934/r21_prof4.pkl','/var/tmp/e934/r27_M1.pkl','/var/tmp/e934/r49_m1p0_482.pkl','/var/tmp/e934/r42_mubpos.pkl',
     '/var/tmp/e934/r43_killfile.json','/var/tmp/e934/r43_typex.pkl','/var/tmp/e934/r43_hfeas.pkl','/var/tmp/e934/r23_s2e15.pkl',
     '/var/tmp/e934/r24_s2f15.pkl','/var/tmp/e934/r38_mub.pkl','/var/tmp/e934/r24_dual_alive.pkl','/var/tmp/e934/r28_verdicts.pkl']
INP+=[a for a in os.environ.get('MUBNEG','').split(',') if a]
meta=dict(dump=dump,dump_sha256=sha,n_pi=n,n_cols=NV,n_cons=len(cons),
          inputs={f:hashlib.sha256(open(f,'rb').read()).hexdigest() for f in INP if os.path.exists(f)},
          rebuild="cd scripts/lat2t/r41 && TYPEX=1 HSPLIT=1 KILLFILE=/var/tmp/e934/r43_killfile.json MUBPOS=/var/tmp/e934/r42_mubpos.pkl SPLIT=275989 SP44=1 "
                  "HMUB=/var/tmp/e934/r49_m1p0_482.pkl METHOD=highs-ds PERTURB=0.001 MUBNEG=%s DUMPLP=%s python3 lp41.py; "
                  "cd ../r49 && python3 exactdual52.py DUMP DUAL.json && python3 export52.py DUMP DUAL.json OUT.json.gz"%(os.environ.get('MUBNEG',''),dump),
          conventions="lb=0 all columns; ub null=free, 0=fixed-zero; max-form lam: mu_j <= (A^T lam)_j on live columns; '<=' lam>=0, '>=' lam<=0, '=' free",
          commit_lp41=os.popen('git rev-parse HEAD').read().strip())
with gzip.open(out,'wt') as f: json.dump(dict(meta=meta,cols=cols,cons=cons,lam=lam),f,separators=(',',':'))
print('wrote',out,'cons',len(cons),'cols',len(cols),'lam',len(lam),'sha256',hashlib.sha256(open(out,'rb').read()).hexdigest())
