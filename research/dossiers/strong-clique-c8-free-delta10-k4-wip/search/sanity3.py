import json,sys,itertools,typecp2
from gen43 import check, QD
cases=[('C7_14_235',[(1,3),(2,3)]),('C6_15_8',[(1,3),(2,3)]),('C7_16_334',[(2,3)]),('C7_15_294',[(0,1),(2,3)]),('C7_13_137',[(0,1),(0,3),(1,2)])]
bad=0
for name,F in cases:
    q,cq=QD[name]; CQ=[(a+4,b+4) for a,b in cq]
    for mm in ([2,2,2,2],[1,2,2,2],[2,2,1,1],[3,1,1,1],[1,1,1,3],[3,2,2,1],[2,3,2,2],[0,0,0,5],[5,0,0,0],[0,4,0,0]):
        g=check(F,mm,q,cq); r=typecp2.run(4,F,q=q,CQ=CQ,nmin=mm,target=0,timeout=120,workers=4,maxconn=2)['status']
        flag='' if not (g is None and r in ('OPTIMAL','FEASIBLE')) else '  <<< UNSOUND'
        if flag: bad+=1
        print(name,F,mm,'gen43',('CLOSED' if g is None else 'open'),'cp',r,flag,flush=True)
print('unsound',bad)
