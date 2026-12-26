# Round 52 (_107 (2), _109): provenance check of an export52 file against the pinned source pickles.
# For every pi column: recompute mu from its provenance source and check the export's exact rational equals it; for every
# exact (kill-based) column check the kill record against the source file (sha256 and the recorded entry), and that the
# record is a real kill: KILL0 -> status 'killed' at that survivor position; MUBNEG -> fingerprinted file, integer entry -s.
# Also: every column with a kill record has mu <= the stage-1 value it replaces is NOT needed (any valid bound may be used).
import sys,json,gzip,pickle,hashlib,random
from fractions import Fraction as Q
X=json.load(gzip.open(sys.argv[1],'rt')); npi=X['meta']['n_pi']; INP=X['meta']['inputs']
def sha(f): return hashlib.sha256(open(f,'rb').read()).hexdigest()
for f,h in INP.items(): assert sha(f)==h, ('input hash changed',f)
P='/var/tmp/e934/'
M1=pickle.load(open(P+'r27_M1.pkl','rb')); HM=pickle.load(open(P+'r49_m1p0_482.pkl','rb')); MP=pickle.load(open(P+'r42_mubpos.pkl','rb'))
Pr=pickle.load(open(P+'r21_prof4.pkl','rb')); s1=[i for i in range(len(Pr)) if M1[i]>=0]; random.Random(2).shuffle(s1)
cache={}
def load(f):
    if f not in cache:
        d=pickle.load(open(f,'rb')); cache[f]=d[1] if isinstance(d,tuple) else d
    return cache[f]
cnt={}
for c in X['cols'][:npi]:
    j,ub,mu,pv,ex,kr,i,h=c; mu=Q(mu); cnt[pv]=cnt.get(pv,0)+1
    if pv=='M1': assert mu==Q(M1[i])
    elif pv=='HMUB': assert mu==Q(HM[(i,h)])
    elif pv=='MUBPOS':
        v=MP[i]; assert kr[0]=='MUBPOS' and kr[2]==INP[kr[1]] and v[0]<v[1]==float(M1[i]) and v[0]==int(v[0]) and mu==int(v[0])
    elif pv=='KILL0':
        tag,f,hsh,pos,st=kr; assert tag=='KILL0' and hsh==INP[f] and st=='killed' and mu==0
        L=dict((jj,s) for jj,s in load(f)); assert L[pos]=='killed' and s1[pos]==i, ('KILL0 record',i)
    elif pv=='MUBNEG':
        tag,f,hsh,fp,ii,v=kr; G=load(f); assert tag=='MUBNEG' and hsh==INP[f] and G['__fp__']==fp and ii==i
        assert type(G[i][0]) is int and list(G[i])==v and mu==G[i][0] and mu<=0
    else: raise SystemExit('provenance not allowed in certificate: '+pv)
    if ex: assert pv in ('KILL0','MUBNEG'), ('exact column without kill provenance',j)
fps={load(f)['__fp__'] for f in INP if 'fp' in f or 'rekill' in f or 'chase' in f}
print('provenance',cnt,'MUBNEG fingerprints',fps)
print('PROV52 PASS')
