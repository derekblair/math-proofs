# Round 43: re-verify every R43 certificate in a directory (exact fractions, verify37.check_profile with vmodel37.R43 = True).
# Usage: verify43.py CERTDIR [killfile.json]  -> checks roster_<id>.json.gz against the roster pickle and ip_XXX against
# profiles37.json; with a killfile, also reports killed ids that lack a certificate. Exit 0 iff all OK and none missing.
import os, sys, json, gzip, glob
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); sys.path.insert(0,os.path.join(H,'..','r37'))
import vmodel37, verify37, pickle
_P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
def prof(i):   # same conversion as t43.prof (kept solver-free here)
    q=_P[i]; p={k:q[k] for k in ('cp2','cp3','e','lam2','n111','n222','n333')}
    p['types']=[[list(t),c] for t,c in q['types']]; p['E']=[[list(a),b] for a,b in q['E'].items()]; return p
cd=sys.argv[1]; bad=0; ok=0
D=json.load(open(os.path.join(H,'..','r37','profiles37.json')))
for f in sorted(glob.glob(os.path.join(cd,'*.json.gz'))):
    b=os.path.basename(f); c=json.load(gzip.open(f,'rt'))
    if b.startswith('roster_'): p=prof(int(b[7:-8]))
    else: p=D['ip'][int(b[3:6])]
    r43=c.get('r43'); vmodel37.R43=1 if r43 is True else (r43 if r43 in (1,2) else 0)
    if c.get('profile')!=p or not vmodel37.R43: print(b,'FAIL profile/r43 flag'); bad+=1; continue
    r,msg,st=verify37.check_profile(p,c['trees'],sb=(c.get('sb') if c.get('sb') in ('g','g1','ga','gb') else bool(c.get('sb',False))))
    ok+=r; bad+=not r
    if not r: print(b,'FAIL',msg)
missing=[]
if len(sys.argv)>2:
    K=json.load(open(sys.argv[2])); missing=[k for k,v in K.items() if v=='killed' and not os.path.exists(os.path.join(cd,'roster_%s.json.gz'%k))]
print('VERIFIED',ok,'FAILED',bad,'killed-without-cert',len(missing),missing[:20])
sys.exit(0 if bad==0 and not missing else 1)
