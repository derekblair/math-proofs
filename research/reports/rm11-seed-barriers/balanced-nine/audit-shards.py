from pathlib import Path
from sys import argv
import re
j,k,n=map(int,argv[1:4])
variant=argv[4] if len(argv)==5 else "m31-right-xor-gate"
assert variant in ("m31-right-xor-gate","m31-orbit-mask","m31-phase-table","m31-right-three-planes")
assert 1<=n<=128 and n&(n-1)==0
root=Path(__file__).resolve().parent
out=[]
for h in range(n):
 f=root/f'k10-12/results/{j}-{k}-{h}-{n}-{variant}.log'
 if not f.exists():continue
 x=f.read_text().splitlines()
 a=tuple(map(int,re.fullmatch(r'terminal '+' '.join([r'(\d+)']*7),x[0]).groups()))
 b=tuple(map(int,re.fullmatch(r'terminal sym (\d+) rows (\d+) capacity (\d+) orbits (\d+)',x[1]).groups()))
 c=tuple(map(int,re.fullmatch(r'terminal 12 0 rows (\d+) tests (\d+) live (\d+)',x[-1]).groups()))
 assert a[2]>=a[3]>=a[4]>=a[5]>=a[6]==b[1]>=b[2]>=b[3]==c[0]
 assert c[1]>=c[2]==len(x)-3
 out.append((h,a,b,c))
print('coverage',len(out),n,'shards present',[h for h,_,_,_ in out])
print('ordered pairs, physical replay sum, live sum',sum(a[2] for _,a,_,_ in out),sum(c[1] for _,_,_,c in out),sum(c[2] for _,_,_,c in out))
if len(out)==n:
 print('terminal coverage; physical replay sums may contain repeated orbits')
