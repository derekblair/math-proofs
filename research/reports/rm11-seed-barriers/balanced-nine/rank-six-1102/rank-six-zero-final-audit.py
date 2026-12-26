from hashlib import sha256
from itertools import product
from pathlib import Path
from collections import Counter
from runpy import run_path
p=Path(__file__).parent
O=run_path(str(p/'rank-six-shard-audit.py'))
M=O['M']; D=O['D']; check=O['check']
assert M=={('8','72','0'):1}
assert D=={('8','72','0'):8,('10','72','0'):9,('12','72','0'):9,('12','72','1'):28,('12','84','1'):22}
Z=p/'zero-sharded-1112'
assert not (Z/'8-15-51-1-1-72-1-0-0-00.out').exists()
F=p/'zero-final-1122'
expected=['00'+''.join(x) for x in product('012',repeat=3)]
assert (F/'manifest').read_text().splitlines()==expected
C=p/'zero-first-1122'
first=['0'*i+str(j) for i in range(5,36) for j in (1,2)]
assert (C/'manifest').read_text().splitlines()==first
def chi(x,y):return 1-2*((x&y).bit_count()&1)
ordinary=sum((7-2*x.bit_count()+chi(x,15)+chi(x,51)+130)%3!=1 for x in range(64))
assert ordinary==36
S=Counter()
files=[]
for base,names in [(F,[v for v in expected if v!='00000']),(C,first)]:
 for n in names:
  f=base/(n+'.out')
  A=check(f,8,0)
  S[base.name,0]+=1
  for j,t in enumerate(A):S[base.name,j+1]+=t
  files.append(str(f.relative_to(p)))
  print('terminal zero tail',sha256(f.read_bytes()).hexdigest(),f.relative_to(p))
assert S['zero-final-1122',0]==26 and S['zero-first-1122',0]==62
print('all replacement shards zero, counts and capacities',sorted(S.items()))
(p/'zero-tail-files-1122.txt').write_text(''.join(x+'\n' for x in files))
