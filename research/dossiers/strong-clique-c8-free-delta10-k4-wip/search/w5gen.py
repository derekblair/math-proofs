# (5,2) e_out in {6,7} residues (cells_w5): close with genU at NU=5 (native, Neon review pending).
import json, itertools, sys
import genU; genU.NU=5
from genU import check
D=10
jobs=[json.loads(l) for l in open('cells_w5.jsonl')]
tot=cl=0; left=[]
for jb in jobs:
    F=[tuple(e) for e in jb['F']]; cq=[tuple(e) for e in jb['CQ']]; q=1+max(max(e) for e in cq); e=len(cq)
    dF=[sum(1 for f in F if x in f) for x in range(5)]; cap=[D-4+dF[x] for x in range(5)]
    need=7*(D-3)+1-(10-len(F))-e
    vecs=[]
    def rec(i,rem,cur):
        if i==5:
            if rem==0: vecs.append(cur)
            return
        for v in range(max(0,rem-sum(cap[i+1:])),min(cap[i],rem)+1): rec(i+1,rem-v,cur+[v])
    rec(0,max(need,0),[])
    o=[m for m in vecs if check(F,m,q,cq) is not None]
    tot+=len(vecs); cl+=len(vecs)-len(o)
    print(jb['F'],jb['Q'],'need',need,'vectors',len(vecs),'open',len(o),o[:3],flush=True)
    left+= [(jb['F'],jb['Q'],m) for m in o]
print('vectors',tot,'closed',cl,'open',len(left))
