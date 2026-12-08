# Round 53: export the pinned source data prov53.py needs as ONE gzip JSON (no pickle), with the sha256 of each original.
# Usage: src53.py EXPORT.json.gz OUT.json.gz
import sys,json,gzip,pickle,hashlib
X=json.load(gzip.open(sys.argv[1],'rt')); npi=X['meta']['n_pi']; INP=X['meta']['inputs']
P='/var/tmp/e934/'
def sha(f): return hashlib.sha256(open(f,'rb').read()).hexdigest()
def L(f):
    d=pickle.load(open(f,'rb')); return d
M1=L(P+'r27_M1.pkl'); HM=L(P+'r49_m1p0_482.pkl'); MP=L(P+'r42_mubpos.pkl'); NP=len(L(P+'r21_prof4.pkl'))
used=[(c[6],c[7]) for c in X['cols'][:npi]]
out=dict(meta=dict(n_profiles=NP,source_sha256={f:sha(f) for f in [P+'r27_M1.pkl',P+'r49_m1p0_482.pkl',P+'r42_mubpos.pkl',P+'r21_prof4.pkl']}|{f:INP[f] for f in INP},
                   export_sha256=hashlib.sha256(open(sys.argv[1],'rb').read()).hexdigest(),
                   note='M1: all profiles (needed for the stage-1 survivor order); HMUB: only keys used by the export; kill files: full'),
         M1={str(i):str(v) for i,v in M1.items()},
         HMUB={'%d,%d'%(i,h):str(HM[(i,h)]) for i,h in sorted(set(used)) if (i,h) in HM},
         MUBPOS={str(i):[v[0] if isinstance(v[0],str) else float(v[0]),float(v[1]) if v[1] is not None else None] for i,v in MP.items()},
         kills={})
for f in INP:
    if f.endswith('r23_s2e15.pkl') or f.endswith('r24_s2f15.pkl'):
        d=L(f); d=d[1] if isinstance(d,tuple) else d; out['kills'][f]=dict(kind='status_list',entries=[[int(j),st] for j,st in d])
    elif '__fp__' in (L(f) if f.endswith('.pkl') and ('fp' in f or 'chase' in f or 'rekill' in f) else {}):
        d=L(f); out['kills'][f]=dict(kind='neg49',fp=d['__fp__'],entries={str(i):list(v) for i,v in d.items() if isinstance(i,int)})
with gzip.open(sys.argv[2],'wt') as g: json.dump(out,g,separators=(',',':'))
print('wrote',sys.argv[2],'sha256',hashlib.sha256(open(sys.argv[2],'rb').read()).hexdigest(),'kill files',list(out['kills']))
