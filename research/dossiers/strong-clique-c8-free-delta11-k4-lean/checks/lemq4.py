import itertools
from qsatk2 import run
ALL=list(itertools.combinations(range(5),2))
Ds={'8a':[e for e in ALL if e not in [(0,1),(2,3)]],'8b':[e for e in ALL if e not in [(0,1),(0,2)]],'9':[e for e in ALL if e!=(0,1)],'10':ALL}
for name,D in Ds.items():
    for nm,F in (('K3',[]),('P3',[(0,2)])):
        for opts in (dict(deg=False),dict(onlyD=True),dict(deg=False,onlyD=True)):
            r=run(F,(3,3,3),D,m=2,**opts); print(name,nm,opts,r[0],r[1],flush=True)
