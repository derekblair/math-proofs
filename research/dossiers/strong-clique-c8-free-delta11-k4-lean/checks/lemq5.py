import itertools
from qsatk2 import run
ALL=list(itertools.combinations(range(5),2))
Ds={'8a':[e for e in ALL if e not in [(0,1),(2,3)]],'8b':[e for e in ALL if e not in [(0,1),(0,2)]],'9':[e for e in ALL if e!=(0,1)],'10':ALL}
for name,D in Ds.items():
    for nm,F in (('K3',[]),('P3',[(0,2)])):
        for m in (2,3):
            r=run(F,(3,0,3),D,m=m,deg=False,onlyD=True); print(name,nm,'m',m,'n=(3,0,3) no-deg onlyD',r[0],r[1],flush=True)
        r=run(F,(2,0,3),D,m=2,deg=False,onlyD=True); print(name,nm,'n=(2,0,3) (expect SAT possible)',r[0])
