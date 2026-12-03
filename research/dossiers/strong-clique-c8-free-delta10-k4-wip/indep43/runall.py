import json,time,collections,sys
from run import *
d=json.load(open('../search/ext43.json'))
res=[]; cnt=collections.Counter(); openv=[]
t0=time.time()
for Q,F,c,left in d:
    e=len(cq[Q]); leftset={tuple(x) for x in left}
    for m in vectors(F,e):
        st,out=run_lab(cq[Q],F,m)
        cnt[st]+=1
        res.append(dict(Q=Q,F=F,m=list(m),status=st,in_left=(m in leftset)))
        if st=='OPEN': openv.append((Q,F,m))
json.dump(res,open('runall_results.json','w'))
print(cnt, 'time',time.time()-t0)
print('open:',openv[:20], len(openv))
print('EXT-closed vs gen43/ext43 leftover mismatch:')
mm=[r for r in res if (r['status']=='EXT')==r['in_left']]
print(len(mm), mm[:10])
