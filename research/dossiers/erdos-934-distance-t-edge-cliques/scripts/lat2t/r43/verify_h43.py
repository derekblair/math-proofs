# Round 43: verify the anchor-overlap exclusions of hsplit43.py (exact fractions, solver-free).
# Each /var/tmp/e934/r43/hsplit/h_<id>.json.gz holds IP trees for the anchor reps proved infeasible (R43 version 2 rows).
# A rep r is accepted as excluded iff its tree passes the same checks as verify37.check_profile (independent ub, exact cut
# re-derivation, leaf walk). Then the feasible-h list in r43_hfeas.pkl must equal {h(rep) : rep not excluded}.
import os, sys, json, gzip, glob, pickle
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,'..','r37'))
import vmodel37, verify37
from verify37 import model, indep_ub, derive_cut, walk
HOF={((0,1),(0,1)):2,((0,1),(0,2)):1,((0,1),(2,3)):0}
_P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
def prof(i):
    q=_P[i]; p={k:q[k] for k in ('cp2','cp3','e','lam2','n111','n222','n333')}
    p['types']=[[list(t),c] for t,c in q['types']]; p['E']=[[list(a),b] for a,b in q['E'].items()]; return p
def rep_ok(p,rep,tree):
    keys,rows,ub,cls=model(p,rep,sb=False); iub=indep_ub(p,keys,cls)
    if iub is None or list(iub)!=list(ub): return False
    st=dict(leaves=0,empty=0)
    if isinstance(tree,dict) and set(tree)=={'cuts','tree'}:
        rows=list(rows)
        for w in tree['cuts']:
            cut=derive_cut(rows,w,list(iub))
            if cut is None: return False
            rows.append(cut)
        tree=tree['tree']
    return walk(rows,[0]*len(keys),list(iub),tree,st)
HF=pickle.load(open('/var/tmp/e934/r43_hfeas.pkl','rb')); bad=0; full=[]
for i,hs in sorted(HF.items()):
    f='/var/tmp/e934/r43/hsplit/h_%d.json.gz'%i; ex=set()
    if os.path.exists(f):
        c=json.load(gzip.open(f,'rt'))
        if c.get('profile')!=prof(i): print(i,'profile mismatch'); bad+=1; continue
        vmodel37.R43=2
        for kk,tree in c['trees'].items():
            rep=tuple(tuple(x) for x in json.loads(kk))
            if rep in HOF and rep_ok(prof(i),rep,tree): ex.add(HOF[rep])
            else: print(i,'rep',kk,'FAILS'); bad+=1
    if sorted(set(HOF.values())-ex)!=list(hs): print(i,'feasible-h mismatch',hs,ex); bad+=1
    if not hs: full.append(i)
print('profiles',len(HF),'all-h killed',len(full),'errors',bad)
json.dump(full,open('/var/tmp/e934/r43_hkill_full.json','w'))
sys.exit(1 if bad else 0)
