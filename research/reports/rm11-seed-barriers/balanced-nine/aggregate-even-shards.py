import re,sys
from pathlib import Path
d=Path(sys.argv[1]);jobs=[tuple(map(int,l.split())) for l in (d/'jobs').read_text().splitlines()]
tot=0;last=0;counts=[0]*6;meta=None;best=256
for l,r in jobs:
 p=d/f'{l}.out'
 if not p.exists():continue
 rows=p.read_text().splitlines()
 a,b,c,done=map(int,re.fullmatch(r'SHARD (\d+) (\d+) of (\d+) tested (\d+)',rows[0]).groups())
 assert a==l and b==min(r,c) and done==b-a and 0<=a<b<=c
 assert a>=last;last=b
 m=re.fullmatch(r'TOTAL ([0-9a-f/]+) raw (\d+) distinct odd-sign triples (\d+) odd geometries (\d+) extensible unsigned (\d+) even geometries (\d+) full checks (\d+) scalar (\d+) best (\d+) hits (\d+)', rows[1])
 assert len(rows)==2 and m and int(m[4])==c and int(m[10])==0
 mm=(m[1],int(m[2]),c)
 assert meta in (mm,None)
 meta=mm;tot+=done;best=min(best,int(m[9]))
 for i,k in enumerate((3,5,6,7,8,10)):counts[i]+=int(m[k])
print(meta, 'terminal',tot,'counts',counts,'best',best)
if meta is None or tot!=meta[2]:sys.exit(2)
