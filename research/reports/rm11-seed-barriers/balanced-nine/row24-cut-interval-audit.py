from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess,time
r=Random(212)
for _ in range(3000):
 w=r.choices(range(5),k=r.randrange(9)); s=sorted(w); d=r.randrange(len(w)+1)
 sums=[sum(k) for k in combinations(w,d)]
 assert min(sums)==sum(s[:d]) and max(sums)==sum(s[len(s)-d:])
print('3,000 explicit bin-subset extrema agree with sorted-cut bounds',flush=True)
base='./rank7-generic-projection-canonical-cache'
fast='./rank7-generic-projection-cut-interval'
jobs=[]
for q in (10,11,12,13,14):
 c=Path(f'generic-24-q{q}.cases').read_text().splitlines()
 files=sorted(Path('row24-distance').glob(f'{q}-*.ok'))
 for f in r.sample(files,min(len(files),4)):
  jobs.append((f.name,'generic-24.cfg',c[int(f.stem.split('-')[1])]))
def check(t):
 name,conf,scope=t; res=[]
 for e in [base,fast]:
  t0=time.perf_counter()
  a=subprocess.check_output([e,conf,*scope.split()],text=True,timeout=120).splitlines()
  res.append((a,time.perf_counter()-t0))
 old,new=map(lambda t:t[0],res)
 assert old[0]==new[0] and old[-1].split()[:12]==new[-1].split()[:12],(name,res)
 return name,*[round(dt,4) for _,dt in res]
with ThreadPoolExecutor(max_workers=4) as p:
 for t in p.map(check,jobs): print('MATCH',*t,flush=True)
print('Verified differential cases:',len(jobs),flush=True)
conf='synthetic-live-control/control.cfg'
scope=Path('synthetic-live-control/control.profile').read_text().split()
out=subprocess.check_output([fast,conf,*scope],text=True,timeout=120).splitlines()
x=list(map(int,next(l for l in out if l.startswith('LIVE ')).split()[1:]))
short=list(map(int,Path(conf).read_text().splitlines()[2].split()))
assert len(x)==len(set(x))==21 and min(x)>=0 and max(x)<128
def w(xs,f):return sum((-1)**((a&f).bit_count()%2) for a in xs)
assert all(abs(w(short,f))+abs(w(x,f))<=11 for f in range(1,128))
old=subprocess.check_output([base,conf,*scope],text=True,timeout=120).splitlines()
assert old==out
print('Synthetic live transcript agrees; independent Walsh cuts passed',flush=True)
