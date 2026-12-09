# Round 54 (board _141, Cleveland items 1-3 + input digests of item 4): FRESH-PROCESS roster / exclusion / h / zero-mask export.
# Does NOT import or exec lp38/lp41. Re-derives from the raw inputs, independently re-implementing:
#   profile keys and per-profile content digests (optionally REGEN=1: re-enumerates g6_enum.profiles(4) and compares in order);
#   the Lemma 24.1 dual-alive fixpoint (compared to r24_dual_alive.pkl);
#   the Lemma 43.1 TYPEX type set and kill roster (compared to r43_typex.pkl);
#   every per-root exclusion with ALL reasons that hold, each tagged with a certificate class;
#   the HSPLIT h roster (killed h included), HKILL, and the fixed-zero mask with its reasons;
# then compares the ordered pi-column roster (i,h) and the mask (ub==0) against the R52 export r52c_lp.json.gz.
# Certificate classes:
#   RECOMPUTED  pure computation re-done here from profile contents (fixpoint / enumeration); rests on the cited lemma only
#   RULE        predicate re-evaluated here on profile contents; correctness rests on a written hand proof (cited)
#   TRUSTED     solver verdict (HiGHS MILP / LP infeasible) with no exported certificate; listed, not bound
# Usage: python3 roster54.py OUT_DIR   (env REGEN=1 to re-enumerate profiles, ~4 min)
import sys, os, json, gzip, pickle, hashlib, re, ast, itertools, time
from collections import Counter
OUT=sys.argv[1]; os.makedirs(OUT,exist_ok=True)
HERE=os.path.dirname(os.path.abspath(__file__)); LAT=os.path.dirname(HERE); DOSS=os.path.dirname(os.path.dirname(LAT))
E='/var/tmp/e934/'
def sha(f): return hashlib.sha256(open(f,'rb').read()).hexdigest()
REQ=[E+'r21_prof4.pkl',E+'r24_dual_alive.pkl',E+'r28_verdicts.pkl',E+'r43_hfeas.pkl',E+'r43_typex.pkl',E+'r43_killfile.json',
     E+'r27_M1.pkl',E+'r23_s2e15.pkl',E+'r24_s2f15.pkl',E+'r38_mub.pkl',E+'r42_mubpos.pkl',E+'r49_m1p0_482.pkl']
OPT=[E+'r27_zrun.pkl',E+'r27_zrunB.pkl',E+'r28_gen28.pkl',E+'r26_gen.pkl',E+'r24_s2e_alive_keys.pkl',
     E+'r52_bulkfinal.fp.pkl',E+'r52_chase_snap.pkl',E+'r52_r38rekill.fp.pkl',
     os.path.join(DOSS,'notes/neon28/RESIDUAL_35.txt')]
SRC=[os.path.join(LAT,f) for f in ['r21/g6_enum.py','r29/thm29.py','r38/lp38.py','r41/lp41.py','r23/duality24.py','r43/typex43.py','r28/merge28.py']]+[os.path.abspath(__file__)]
INP={f:(sha(f) if os.path.exists(f) else 'ABSENT') for f in REQ+OPT+SRC}
for f in REQ: assert INP[f]!='ABSENT',f
P=pickle.load(open(E+'r21_prof4.pkl','rb')); N=len(P)
# ---- item 1: profile keys + content digests -------------------------------------------------------------------------
EDG=[(1,5),(1,6),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)]
def key(p): return (p['cp2'],p['cp3'],p['e'],p['lam2'],p['n111'],p['n222'],p['n333'],tuple((tuple(t),n) for t,n in p['types']),tuple(p['E'].get(q,0) for q in EDG))
def canon(p):   # canonical JSON of the full profile dict (types/E included exactly)
    d={k:v for k,v in p.items() if k not in ('types','E')}
    d['types']=[[list(t),n] for t,n in p['types']]; d['E']=sorted([[list(a),b] for a,b in p['E'].items()])
    return json.dumps(d,sort_keys=True,separators=(',',':'))
CAN=[canon(p) for p in P]; KEYS=[key(p) for p in P]
assert len(set(KEYS))==N, 'duplicate profile keys'
nonedg=sum(1 for p in P if not set(p['E'])<=set(EDG)|{(3,3)})   # E[(3,3)] is determined and not part of key()
regen=None
if os.environ.get('REGEN')=='1':
    sys.path.insert(0,os.path.join(LAT,'r21')); import g6_enum
    t=time.time(); Q=g6_enum.profiles(4); dt=time.time()-t
    same=len(Q)==N and all(canon(q)==c for q,c in zip(Q,CAN))
    regen=dict(n=len(Q),identical_in_order=bool(same),seconds=round(dt,1),
               first_diff=None if same else next((i for i,(q,c) in enumerate(zip(Q,CAN)) if canon(q)!=c),min(len(Q),N)))
    del Q
prof_digest=hashlib.sha256('\n'.join(CAN).encode()).hexdigest()
# ---- Lemma 24.1 dual-alive fixpoint (independent) ------------------------------------------------------------------
def tall(p): return [(tuple(t),c) for t,c in [((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+[(tuple(t),c) for t,c in p['types']] if c]
TS=[frozenset(t[:3] for t,c in tall(p)) for p in P]
alive=list(range(N)); dual_iter=[]
while True:
    present=set().union(*[TS[i] for i in alive]); bad={t for t in present if (t[1],t[0],t[2]) not in present}
    dual_iter.append(dict(alive=len(alive),forbidden=sorted(map(list,bad))))
    new=[i for i in alive if not (TS[i]&bad)]
    if len(new)==len(alive): break
    alive=new
ALIVE_PKL=pickle.load(open(E+'r24_dual_alive.pkl','rb'))
dual_match=list(map(int,ALIVE_PKL))==alive
dualdead_round={}
rem=set(range(N)); cur=list(range(N))
for it,d in enumerate(dual_iter,1):
    bad={tuple(t) for t in d['forbidden']}
    for i in cur:
        if TS[i]&bad: dualdead_round[i]=(it,sorted(map(list,TS[i]&bad)))
    cur=[i for i in cur if not (TS[i]&bad)]
assert cur==alive
# ---- Lemma 43.1 TYPEX (independent enumeration of parent configurations) -------------------------------------------
def feasible_types():
    ok=set(); B=range(6)
    for m in range(1,7):
        for big in ([],[2],[2,2],[3]):
            if len(big)>m: continue
            n1=m-len(big)
            for As in itertools.product(*[itertools.combinations(B,p) for p in big]):
                if len(set(As))<len(As): continue
                for ones in itertools.combinations_with_replacement(B,n1):
                    S=list(As)+[(t,) for t in ones]
                    if all(sum(len(a)-1 for a in As if t in a)+max(0,sum(1 for a in S if t in a)-1)<=2 for t in B):
                        ok.add((len(set().union(*map(set,S))),m,sum(map(len,S))))
    return ok
OK=feasible_types()
seen=set(t[:3] for p in P for t,c in p['types'])
X=sorted(t for t in seen if t not in OK or (t[1],t[0],t[2]) not in OK)
XS=set(X); TXkill=[i for i,p in enumerate(P) if any(tuple(t[:3]) in XS for t,c in p['types'])]
TXP=pickle.load(open(E+'r43_typex.pkl','rb'))
typex_match=(sorted(map(tuple,TXP['types']))==X, list(TXP['kill'])==TXkill)
# ---- per-root exclusion predicates and dead-key sources -------------------------------------------------------------
def starkill(p):
    n=p['n222']; return p['cp2']==p['cp3']==p['e']==0 and p['n111']==0 and all(tuple(t)==(4,4,4,0) for t,c in p['types']) and n>0 and not (n>=15 and n%5==0)
def thm1(p):
    if p['e'] or p['cp3']: return False
    T=tall(p)
    if any(t[2]>4 for t,c in T) or not any(t[:3]==(2,4,4) for t,c in T): return False
    if sum(c for t,c in T if t[2]==4)<17-p['cp2']: return True
    return p['cp2']==0 and sum(c*(6-t[1])*(t[2]-t[0]) for t,c in T)<20
def thm2(p):
    if p['e'] or p['cp2'] or p['cp3']: return False
    T=tall(p)
    if any(t[:3] not in [(2,2,2),(3,3,3),(3,4,4),(4,4,4)] for t,c in T): return False
    return 1<=sum(c for t,c in T if t[:3]==(3,4,4))<=4
def prop4(p): return p['cp3']==0 and any(t[3]==2 and t[1]==1 for t,c in p['types'])
def k33(p):
    T={}
    for t,c in tall(p): T[t[:3]]=T.get(t[:3],0)+c
    n3=p['n333']
    def eqT(d):
        d=dict(d); d[(3,3,3)]=n3; d={a:b for a,b in d.items() if b}; return T==d
    return p['cp2']==p['cp3']==p['e']==0 and (
      (p['n222']==5 and eqT({(2,2,2):5,(2,4,4):1,(3,5,5):1,(4,4,4):14})) or
      (p['n222']==5 and eqT({(2,2,2):5,(2,4,4):1,(3,4,4):2,(4,4,4):12,(4,5,5):1})) or
      (p['n222']==4 and eqT({(2,2,2):4,(2,3,3):1,(2,4,4):2,(4,4,4):12,(5,5,5):1})))
V=pickle.load(open(E+'r28_verdicts.pkl','rb'))
PERROOT={'FARKAS','HAND','HAND-T1','HAND-T2','IP','IP28','LPKILL'}
DEADSRC={}   # key -> list of source tags
for k,v in V.items():
    for tg in sorted(set(v)&PERROOT): DEADSRC.setdefault(k,[]).append('verdict:'+tg)
for f,tg in [(E+'r27_zrun.pkl','zrun'),(E+'r27_zrunB.pkl','zrunB'),(E+'r28_gen28.pkl','gen28')]:
    if os.path.exists(f):
        for k,st in pickle.load(open(f,'rb')):
            if st=='killed': DEADSRC.setdefault(k,[]).append(tg)
KI={k:i for i,k in enumerate(KEYS)}
res44=[k for k,v in V.items() if not v]; Lk={KEYS[i]:P[i] for i in alive}
r41=[k for k in res44 if not k33(Lk[k])]
def sig(p): return ((p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['n333'],tuple(sorted((tuple(t),c) for t,c in p['types'])))
def psig(l):
    g=re.match(r"\[cp2=(\d+),cp3=(\d+),e=(\d+),lam2=(\d+)\] n111=(\d+) n222=(\d+) n333=(\d+) types=(.*)$",l.strip()).groups()
    return ((int(g[0]),int(g[1]),int(g[2]),int(g[3])),int(g[4]),int(g[5]),int(g[6]),tuple(sorted(ast.literal_eval(g[7]))))
LS=[psig(l) for l in open(os.path.join(DOSS,'notes/neon28/RESIDUAL_35.txt')).read().strip().split('\n')]
bysig={}
for k in r41: bysig.setdefault(sig(Lk[k]),[]).append(k)
HANDLINES=[10,18,22,24,25,26,27,28,34,36,39]
for ln in HANDLINES:
    for k in bysig[LS[ln-1]]: DEADSRC.setdefault(k,[]).append('RESIDUAL_35:line%d'%ln)
CLS={'starkill':'RULE','thm1':'RULE','thm2':'RULE','prop4':'RULE','k33':'RULE','verdict:HAND':'RULE','verdict:HAND-T1':'RULE',
     'verdict:HAND-T2':'RULE','verdict:FARKAS':'TRUSTED','verdict:IP':'TRUSTED','verdict:IP28':'TRUSTED','verdict:LPKILL':'TRUSTED',
     'zrun':'TRUSTED','zrunB':'TRUSTED','gen28':'TRUSTED','not_dual_alive':'RECOMPUTED'}
CITE={'not_dual_alive':'Lemma 24.1 (type duality) fixpoint, re-run here','starkill':'(*) corollary, LOG 27.2','thm1':'Theorem 1, LOG 29.2 (ANSWER_29)',
      'thm2':'Theorem 2, LOG 29.2 (ANSWER_29)','prop4':'Proposition 4 (CLOSURE_1299)','k33':'round-33 hand kills (lp38 k33)',
      'verdict:HAND':'(*) corollary r27 27.2 (r28_verdicts)','verdict:HAND-T1':'Theorem 1 (r28_verdicts)','verdict:HAND-T2':'Theorem 2 (r28_verdicts)',
      'verdict:FARKAS':'r26 core_farkas exact Farkas certificate: NOT exported in the dossier','verdict:IP':'HiGHS MILP infeasible (r27 zrun test_z), no certificate',
      'verdict:IP28':'HiGHS MILP infeasible (r28 gen28), no certificate','verdict:LPKILL':'LP infeasible (r26 gen_run), certificate not exported',
      'zrun':'r27_zrun.pkl HiGHS MILP verdict, no certificate','zrunB':'r27_zrunB.pkl HiGHS MILP verdict (second encoding), no certificate',
      'gen28':'r28_gen28.pkl HiGHS MILP verdict, no certificate','RESIDUAL_35':'hand per-root argument in notes/neon28/RESIDUAL_35.txt (written; matched by type signature)'}
def cls(r): return 'RULE' if r.startswith('RESIDUAL_35') else CLS[r]
RANK={'RECOMPUTED':0,'RULE':1,'TRUSTED':2}
ASET=set(alive); roster=[]; idx=[]
for i in range(N):
    p=P[i]
    if i not in ASET: reasons=['not_dual_alive']
    else:
        reasons=[nm for nm,f in [('starkill',starkill),('thm1',thm1),('thm2',thm2),('prop4',prop4),('k33',k33)] if f(p)]+DEADSRC.get(KEYS[i],[])
    best=min((cls(r) for r in reasons),key=RANK.get) if reasons else None
    if not reasons: idx.append(i)
    roster.append(dict(i=i,key_sha=hashlib.sha256(repr(KEYS[i]).encode()).hexdigest()[:16],content_sha=hashlib.sha256(CAN[i].encode()).hexdigest()[:16],
                       included=not reasons,reasons=reasons,best_class=best,
                       dual_round=dualdead_round.get(i,[None])[0]))
# ---- HSPLIT h roster, HKILL, zero mask -------------------------------------------------------------------------------
HF=pickle.load(open(E+'r43_hfeas.pkl','rb')); KF=json.load(open(E+'r43_killfile.json'))
KS={int(k) for k,v in KF.items() if v=='killed'}; TXS=set(TXkill)
hroster=[]; cols=[]; HK=set()
for i in idx:
    if P[i]['cp2']==2:
        hs=list(HF[i]) if i in HF else [0,1,2]; src='r43_hfeas' if i in HF else 'default(all h)'
        hroster.append(dict(i=i,feasible=hs,killed=[h for h in (0,1,2) if h not in hs],source=src,
                            killed_class='TRUSTED (r43/hsplit43 anchor-rep HiGHS IP infeasible, no certificate)' if len(hs)<3 else None))
        if not hs: HK.add(i); hs=[0]
        cols+=[(i,h) for h in hs]
    else: cols.append((i,-1))
mask=[]
for j,(i,h) in enumerate(cols):
    rs=(['KILLFILE']if i in KS else [])+(['TYPEX'] if i in TXS else [])+(['HKILL'] if i in HK else [])
    if rs: mask.append(dict(j=j,i=i,h=h,reasons=rs,best_class='RECOMPUTED' if 'TYPEX' in rs else 'TRUSTED'))
# ---- compare to R52 export ------------------------------------------------------------------------------------------
X52=json.load(gzip.open(os.path.join(LAT,'r49/r52c_lp.json.gz')))
pic=[(c[6],c[7]) for c in X52['cols'][:X52['meta']['n_pi']]]; z52=[j for j,c in enumerate(X52['cols'][:X52['meta']['n_pi']]) if c[1]==0]
ycols_zero=sum(1 for c in X52['cols'][X52['meta']['n_pi']:] if c[1]==0)
cmp=dict(n_pi_regen=len(cols),n_pi_r52=len(pic),roster_order_identical=pic==cols,
         first_roster_diff=None if pic==cols else next((j for j,(a,b) in enumerate(zip(pic,cols)) if a!=b),min(len(pic),len(cols))),
         zero_mask_identical=z52==[m['j'] for m in mask],n_zero_regen=len(mask),n_zero_r52=len(z52),y_cols_fixed_zero_r52=ycols_zero,
         r52_inputs_sha_agree={f:(INP.get(f)==s) for f,s in X52['meta']['inputs'].items()})
# ---- summaries --------------------------------------------------------------------------------------------------------
ex=[r for r in roster if not r['included']]
summ=dict(n_profiles=N,n_dual_alive=len(alive),n_included_profiles=len(idx),n_absent=len(ex),
          absent_by_best_class=Counter(r['best_class'] for r in ex),
          absent_by_reason_set=Counter('+'.join(sorted(set(x.split(':line')[0] for x in r['reasons']))) for r in ex),
          absent_trusted_only=[r['i'] for r in ex if r['best_class']=='TRUSTED'],
          zero_by_reason_set=Counter('+'.join(m['reasons']) for m in mask),zero_by_best_class=Counter(m['best_class'] for m in mask),
          zero_trusted_only_cols=[m['j'] for m in mask if m['best_class']=='TRUSTED'],
          h_profiles=len(hroster),h_with_killed_h=sum(1 for h in hroster if h['killed']),h_killed_pairs=sum(len(h['killed']) for h in hroster),h_partial_kill_profiles=[h['i'] for h in hroster if h['killed'] and h['feasible']],hkill=sorted(HK),
          dual_alive_matches_pickle=dual_match,dual_iterations=dual_iter,typex_types=X,typex_matches_pickle=typex_match,
          killfile=Counter(KF.values()),killfile_killed_in_roster=len(KS&set(idx)),profile_regen=regen,profiles_digest=prof_digest,
          profiles_with_E_outside_key_and_33=nonedg,compare_r52=cmp,cites=CITE)
M1=pickle.load(open(E+'r27_M1.pkl','rb'))
summ['absent_with_M1_pos']=sum(1 for r in ex if M1[r['i']]>0)
summ['absent_M1_pos_by_best_class']=Counter(r['best_class'] for r in ex if M1[r['i']]>0)
json.dump(dict(inputs=INP,summary=summ),open(os.path.join(OUT,'r54_summary.json'),'w'),indent=1,default=str)
def gzw(fn,txt):   # deterministic gzip (mtime=0, no name) so the file sha256 is reproducible
    b=txt.encode()
    with open(os.path.join(OUT,fn),'wb') as fh:
        with gzip.GzipFile(filename='',mode='wb',fileobj=fh,mtime=0) as g: g.write(b)
    return hashlib.sha256(b).hexdigest()
OUTSHA={'r54_roster.json.gz(content)':gzw('r54_roster.json.gz',json.dumps(dict(inputs=INP,profiles_digest=prof_digest,roster=roster,cols=cols,hroster=hroster,zero_mask=mask),separators=(',',':'))),
        'r54_profiles.json.gz(content)':gzw('r54_profiles.json.gz','\n'.join(CAN))}
for fn in ('r54_roster.json.gz','r54_profiles.json.gz'): OUTSHA[fn]=sha(os.path.join(OUT,fn))
json.dump(OUTSHA,open(os.path.join(OUT,'r54_outputs_sha.json'),'w'),indent=1)
print(json.dumps({k:summ[k] for k in summ if k not in ('absent_trusted_only','zero_trusted_only_cols','dual_iterations','cites')},default=str,indent=1))
