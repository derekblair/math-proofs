from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import fcntl,math,os,subprocess,sys
row=int(sys.argv[1]);root=Path(sys.argv[2]);root.mkdir(exist_ok=True)
skip={tuple(map(int,s.split()[:2])) for s in Path(f'rank7-affine-bound-{row}.tsv').read_text().splitlines()}
cfg=f'generic-{row}.cfg';widths=[int(a,16).bit_count() for a in Path(cfg).read_text().splitlines()[0].split()]
jobs=[]
def choose(n,k):return math.comb(n,k) if 0<=k<=n else 0
def eff(w,k):
 return sum(choose(w,m)*choose(32-w,k-2*m)*(1<<max(0,w+k-3*m-1)) for m in range(k//2+1))
for q in map(int,sys.argv[3:]):
 for i,r in enumerate(Path(f'generic-{row}-q{q}.cases').read_text().splitlines()):
  if (q,i) in skip:continue
  p=root/f'{q}-{i}.ok'
  if p.exists():continue
  a=list(map(int,r.split()));c=[eff(z,k) for z,k in zip(widths,a[5:])]
  which=min(range(4),key=lambda j:c[j]);score=math.log1p(c[which])+1.35*(q-a[1+which])*math.log1p(32-a[1+which])
  jobs.append((score,p,r))
def run(j):
 _,p,r=j
 with p.with_suffix('.lock').open('w') as f:
  try:fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
  except BlockingIOError:return
  if p.exists():return
  try:
   a=subprocess.run(['./rank7-generic-projection-distance-join',cfg,*r.split()],text=True,capture_output=True,check=True,timeout=120)
  except (subprocess.TimeoutExpired,subprocess.CalledProcessError):
   p.with_suffix('.pending').touch();return
  lines=a.stdout.strip().splitlines();b=lines[-1].split()
  assert b[0]=='q' and r.split()==[b[1],*b[3:7],*b[8:12]],(r,a.stdout)
  if lines[0].startswith('LIVE'):
   print(p,r,'physical candidate needs separate verification',flush=True)
   p.with_suffix('.live').write_text(a.stdout);return
  assert len(lines)==2 and lines[0].startswith('phase-test')
  temp=p.with_suffix('.finished');temp.write_text(a.stdout);temp.rename(p)
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_JOBS','3'))) as pool:
 for _ in pool.map(run,sorted(jobs)):pass
