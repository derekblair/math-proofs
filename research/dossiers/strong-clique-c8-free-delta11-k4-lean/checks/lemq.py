import itertools
from qsatk import run
D8a=[e for e in itertools.combinations(range(5),2) if e not in [(0,1),(2,3)]]
D8b=[e for e in itertools.combinations(range(5),2) if e not in [(0,1),(0,2)]]
for D in (D8a,D8b):
  for m in (1,2):
    for nn,F in [((2,2),[]),((2,2),[(0,1)]),((1,1),[]),((2,1),[]),((3,3),[(0,1)]),((6,6),[(0,1)])]:
        r=run(F,nn,D,m=m); print('D',D==D8a and 'a' or 'b','m',m,'n',nn,'F',F,r[0],r[1],r[2] if r[0]=='SAT' else '')
