# Round 53: reviewer-runnable provenance check. Plain python3, reads ONLY two committed gzip-JSON files (no pickle):
#   the LP export (export52) and the source export (src53). Usage: prov53.py EXPORT.json.gz SRC.json.gz [sha_export sha_src]
# Checks every pi column's exact mu against its cited source value, and every kill record against the source entry.
import sys,json,gzip,hashlib,random
from fractions import Fraction as Q
fe,fs=sys.argv[1],sys.argv[2]
he=hashlib.sha256(open(fe,'rb').read()).hexdigest(); hs=hashlib.sha256(open(fs,'rb').read()).hexdigest(); print('sha',he,hs)
if len(sys.argv)>4: assert (he,hs)==(sys.argv[3],sys.argv[4])
X=json.load(gzip.open(fe,'rt')); S=json.load(gzip.open(fs,'rt')); npi=X['meta']['n_pi']
assert S['meta']['export_sha256']==he, 'source export does not belong to this LP export'
SH=S['meta']['source_sha256']
for f,h in X['meta']['inputs'].items():
    if f in SH: assert SH[f]==h, ('input sha disagrees',f)
NP=S['meta']['n_profiles']; M1={int(k):Q(v) for k,v in S['M1'].items()}; assert set(M1)==set(range(NP))
s1=[i for i in range(NP) if M1[i]>=0]; random.Random(2).shuffle(s1)        # stage-1 survivor order (r38/lp38.py)
HM={tuple(int(a) for a in k.split(',')):Q(v) for k,v in S['HMUB'].items()}; MP={int(k):v for k,v in S['MUBPOS'].items()}
K=S['kills']; ST={f:dict((j,st) for j,st in d['entries']) for f,d in K.items() if d['kind']=='status_list'}
cnt={}
for c in X['cols'][:npi]:
    j,ub,mu,pv,ex,kr,i,h=c; mu=Q(mu); cnt[pv]=cnt.get(pv,0)+1
    if pv=='M1': assert mu==M1[i]
    elif pv=='HMUB': assert mu==HM[(i,h)]
    elif pv=='MUBPOS':
        v=MP[i]; assert kr[0]=='MUBPOS' and not isinstance(v[0],str) and v[0]==int(v[0]) and v[0]<v[1] and v[1]==float(M1[i]) and mu==int(v[0])
    elif pv=='KILL0':
        tag,f,hsh,pos,st=kr; assert tag=='KILL0' and hsh==SH[f] and st=='killed' and mu==0 and ST[f][pos]=='killed' and s1[pos]==i, ('KILL0',i)
    elif pv=='MUBNEG':
        tag,f,hsh,fp,ii,v=kr; d=K[f]; e=d['entries'][str(i)]
        assert tag=='MUBNEG' and hsh==SH[f] and d['fp']==fp and ii==i and e==v and isinstance(e[0],int) and Q(e[0])==mu and mu<=0, ('MUBNEG',i)
    else: raise SystemExit('provenance not allowed: '+pv)
    if ex: assert pv in ('KILL0','MUBNEG'), ('exact column without kill provenance',j)
print('provenance',cnt); print('PROV53 PASS')
