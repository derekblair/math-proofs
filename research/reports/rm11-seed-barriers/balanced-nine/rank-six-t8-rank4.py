from itertools import combinations,product
from pathlib import Path
from subprocess import check_output,run
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parent
B=(0,1,2,4,8)
F=set()
for C in combinations(sorted(set(range(16))-set(B)),3):
 for S in product((1,-1),repeat=3):
  W=[sum(s*(-1)**((a&x).bit_count()) for x,s in zip(B+C,(1,)*5+S)) for a in range(16)]
  Q=frozenset(a for a,v in enumerate(W) if v%3)
  if len(Q)!=5:continue
  assert all(v==0 for a,v in enumerate(W) if a not in Q)
  assert sorted(map(abs,W))==[0]*11+[4]*4+[8]
  assert any(len({((a&p).bit_count()%2) for a in Q})==1 for p in range(1,16))
  F.add(Q)
assert len(F)==10
with TemporaryDirectory() as td:
 for src,expected in (
   ('clean', ['candidates 139749120 signed 122952960','0 14 46 5760','1 11 42 34560','2 8 38 172800']),
   ('one-at-H', ['candidates 0 signed 0']),
 ):
  f=Path(td)/src
  run(['c++','-O3','-std=c++20',str(P/f'rank-six-t8-rank4-{src}.cpp'),'-o',str(f)],check=True)
  got=check_output([str(f)],text=True).splitlines()
  assert got==expected,(src,got)
  print(src,'\n'.join(got))
