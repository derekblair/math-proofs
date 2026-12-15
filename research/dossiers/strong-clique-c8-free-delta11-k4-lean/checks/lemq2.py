import itertools
from qsatk import run
D8a=[e for e in itertools.combinations(range(5),2) if e not in [(0,1),(2,3)]]
D8b=[e for e in itertools.combinations(range(5),2) if e not in [(0,1),(0,2)]]
K10=list(itertools.combinations(range(5),2))
def comp(k,E): return [e for e in itertools.combinations(range(k),2) if e not in E]
tests=[('K3',3,[],(2,2,0)),('K3',3,[],(2,2,2)),('K3',3,[],(6,6,6)),('K4',4,[],(2,2,0,0)),('K4',4,[],(2,1,0,0)),('K4',4,[],(1,1,1,1)),('K4',4,[],(1,1,0,0)),('K4',4,[],(2,0,0,0)),
       ('P3',3,[(0,2)],(6,6,6)),('C4',4,[(0,2),(1,3)],(6,6,6,6)),('K4-e',4,[(0,1)],(2,2,0,0)),('K4-e',4,[(2,3)],(2,2,0,0))]
for D,name in ((D8a,'8a'),(D8b,'8b'),(K10,'K5')):
    for nm,k,F,nn in tests:
        r=run(F,nn,D,m=2); print(name,nm,'F',F,'n',nn,r[0],r[1],flush=True)
