# Round 43: certificates for per-root kills that use the R9/R10 rows (vmodel37 with R43 on).
# Usage: cert43.py id1,id2,...   -> /var/tmp/e934/r43/certs/roster_<id>.json.gz  {profile, trees, sb: false, r43: true}
# and immediately re-checks each with verify37.check_profile under vmodel37.R43 = True (exact fractions).
import os, sys, json, gzip
os.environ.setdefault('R43','2')
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); sys.path.insert(0,os.path.join(H,'..','r37'))
import t43, prove37, vmodel37, verify37
from vmodel37 import anchor_reps
assert vmodel37.R43 in (1,2)
OUT='/var/tmp/e934/r43/certs'; os.makedirs(OUT,exist_ok=True)
for i in [int(a) for a in sys.argv[1].split(',')]:
    f=os.path.join(OUT,'roster_%d.json.gz'%i)
    p=t43.prof(i)
    if not os.path.exists(f):
        reps,_=anchor_reps(p['cp2']); trees={}
        for rep in reps:
            tr,inf=prove37.prove(p,rep,int(os.environ.get('CAP','20000')))
            if tr is None: print(i,'FAIL',rep,inf,flush=True); break
            trees[json.dumps(list(map(list,rep)))]=tr
        else:
            with gzip.open(f+'.tmp','wt') as fh: json.dump(dict(profile=p,trees=trees,sb=False,r43=vmodel37.R43),fh)
            os.replace(f+'.tmp',f)
    if os.path.exists(f):
        c=json.load(gzip.open(f,'rt')); assert c['profile']==p and c.get('r43') in (True,1,2)
        print(i,'VERIFY',verify37.check_profile(p,c['trees'],sb=False),flush=True)
