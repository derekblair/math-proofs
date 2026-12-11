from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from random import Random
from runpy import run_path
p=Path(__file__).parent
with redirect_stdout(StringIO()):
 a=run_path(str(p/'rank-eight-d160-w13-no-nine-all-residuals.py'))
rng=Random(9940513)
ctr=0
for z_in in (False,True):
 cases=0
 while cases<600:
  if z_in:
   S=rng.sample(range(1,256),25);z=0
   for x in S:z^=x
   if not z or z in S:continue
   T=[0]+S+[z]
   z=0
  else:
   T=rng.sample(range(256),27);z=0
   for x in T:z^=x
   if z in T:continue
  U=[x^z for x in T]
  if set(U)=={0}:continue
  C=[x//2 for x in U if x%2==0];B=[x//2 for x in U if x%2==1]
  assert len(C)%2==1 and len(B)%2==0
  if not C or not B:continue
  E=[0]*(len(C)+1)
  for d in range(128):
   an=sum((d&x).bit_count()%2 for x in C)
   bn=sum((d&x).bit_count()%2 for x in B)
   small=min(an,len(C)-an)
   other=min(bn,len(B)-bn)
   assert an==(small if small%2==other%2 else len(C)-small)
   E[an]+=1
   ctr+=1
  if E[0]!=1:continue
  assert a['linearA'](tuple(E),len(C),int(z_in))
  cases+=1
print('direct anchored orientations and actual full-rank linear code checks',ctr,'on',1200,'sets')
