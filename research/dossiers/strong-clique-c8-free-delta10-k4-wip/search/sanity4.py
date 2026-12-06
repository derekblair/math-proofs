# soundness probe for gen43: compare with typecp2 on sparse Q (where feasible configurations exist). native.
import json,sys,itertools,random,typecp2
from gen43 import check
random.seed(7)
Qlist=[('P3',3,[(0,1),(1,2)]),('K3',3,[(0,1),(0,2),(1,2)]),('C4',4,[(0,1),(1,2),(2,3),(0,3)]),('K4',4,list(itertools.combinations(range(4),2))),
       ('C5',5,[(0,1),(1,2),(2,3),(3,4),(0,4)]),('K5-e',5,list(itertools.combinations(range(5),2))[1:])]
Fs=[[(1,3),(2,3)],[(0,1),(2,3)],[(2,3)],[],[(1,2),(1,3),(2,3)],[(0,3),(1,3),(2,3)]]
bad=0;n=0;fe=0
for name,q,cq in Qlist:
    for F in Fs:
        for _ in range(4):
            mm=[random.randint(0,6) for _ in range(4)]
            g=check(F,mm,q,cq); CQ=[(a+4,b+4) for a,b in cq]
            r=typecp2.run(4,F,q=q,CQ=CQ,nmin=mm,target=0,timeout=60,workers=4,maxconn=2)['status']
            n+=1; fe+= r in ('OPTIMAL','FEASIBLE')
            u= g is None and r in ('OPTIMAL','FEASIBLE')
            bad+=u
            print(name,F,mm,'gen43',('CLOSED' if g is None else 'open'),'cp',r,'<<< UNSOUND' if u else '',flush=True)
print('tests',n,'cp-feasible',fe,'unsound',bad)
