import itertools
from qsatk import run
ALL=list(itertools.combinations(range(5),2))
Ds={'8a':[e for e in ALL if e not in [(0,1),(2,3)]],'8b':[e for e in ALL if e not in [(0,1),(0,2)]],'9':[e for e in ALL if e!=(0,1)],'10':ALL}
for name,D in Ds.items():
  for m in (1,2,3):
    for nm,F in (('K3',[]),('P3',[(0,2)])):
      for k in (6,5,4,3):
        r=run(F,(k,k,k),D,m=m); print(name,'m',m,nm,'n',k,r[0],r[1],flush=True)
