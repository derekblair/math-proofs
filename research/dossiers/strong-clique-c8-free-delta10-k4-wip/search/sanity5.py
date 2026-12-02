import json,sys,itertools,random,typecp2
from gen43 import check, QD
random.seed(11)
r=json.load(open('ext43.json')); jobs=[(n,[tuple(e) for e in F]) for n,F,_,b in r if b]
bad=n=fe=0
for name,F in random.sample(jobs,12):
    q,cq=QD[name]; CQ=[(a+4,b+4) for a,b in cq]
    for _ in range(5):
        mm=[random.choice([0,0,1,1,2,3]) for _ in range(4)]
        g=check(F,mm,q,cq); s=typecp2.run(4,F,q=q,CQ=CQ,nmin=mm,target=0,timeout=60,workers=4,maxconn=2)['status']
        n+=1; fe+= s in ('OPTIMAL','FEASIBLE'); u= g is None and s in ('OPTIMAL','FEASIBLE'); bad+=u
        print(name,F,mm,'gen43',('CLOSED' if g is None else 'open'),'cp',s,'<<< UNSOUND' if u else '',flush=True)
print('tests',n,'cp-feasible',fe,'unsound',bad)
