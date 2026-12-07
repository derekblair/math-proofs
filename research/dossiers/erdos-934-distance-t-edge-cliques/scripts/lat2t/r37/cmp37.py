# Consistency check: vmodel37 (verifier model) vs gen27.build (the model HiGHS/CP-SAT killed) on the same profile.
import json,sys,numpy as np
sys.path.insert(0,'../r27'); import gen27
from vmodel37 import model, anchor_reps
D=json.load(open('profiles37.json'))
def topk(p): 
    q=dict(p); q['types']=[(tuple(t),c) for t,c in p['types']]; q['E']={tuple(a):b for a,b in p['E']}; return q
bad=0
for idx,p in enumerate(D['ip'][:: max(1,int(sys.argv[1]))]):
    reps,_=anchor_reps(p['cp2'])
    for anc in reps:
        keys,rows,ub,cls=model(p,anc)
        var,A,lo,hi,ub2=gen27.build(topk(p),None,anc)
        # compare as sets of (sorted coefficient multiset, lo, hi) signatures
        s1=sorted((tuple(sorted(r[1].values())),r[2] if r[2] is not None else -1e18,r[3]) for r in rows if r[1])
        s2=sorted((tuple(sorted(int(v) for v in A[k] if v)),lo[k] if np.isfinite(lo[k]) else -1e18,hi[k]) for k in range(len(lo)))
        if len(keys)!=len(var) or s1!=s2: bad+=1; print("DIFF",idx,anc,len(keys),len(var),len(s1),len(s2))
print("compared, diffs:",bad)
