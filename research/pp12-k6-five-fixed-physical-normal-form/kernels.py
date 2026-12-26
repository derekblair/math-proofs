"""Exact pure-gauge kernel and phase accounting by skeleton, independent of rooted tests."""
from collections import Counter
from support_census import rows, components
from skeleton_census import run
from physical_f5 import engine
summary=Counter()
for i,(t,_,val) in enumerate(rows):
    if val[0]!='viable':continue
    _,roster=run(t)
    phases=sum(len(components(m))-1 for m in t)
    repeat=len(set(t))<3
    for S,_ in roster:
        D,H,k,expand,extract,abstract=engine(t,S,0)
        DD,HH,kk,Expand,Extract,Abstract=engine(t,S,2)
        assert len(D)==len(DD) and H==HH and k==kk
        summary[phases,repeat,k]+=1
assert sum(summary.values())==1723
for (n,r,k),count in sorted(summary.items()):
    print('phases',n,'repeated',r,'pure-kernel',k,'skeletons',count)
