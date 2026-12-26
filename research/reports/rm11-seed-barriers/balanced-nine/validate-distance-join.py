from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
work=[]
rows=sum((p.read_text().splitlines() for p in sorted(Path('.').glob('row24-plane-1-2-frontier-*.tsv'))),[])
for q in (7,8,9,15,16,17,18,19,20,21):
 c=[r.split() for r in rows if r.split()[0]==str(q)]
 for a in c[::max(1,len(c)//6)][:6]:
  work.append((24,' '.join(a[:9]),'phase-test '+a[9]+' shared-parity 0 full 0'))
for o,r,n,p in [(14,'18 16 17 17 16 5 3 3 1',2366,2),(26,'17 17 17 16 16 1 9 1 1',20,5),
                (26,'19 18 19 19 19 3 7 1 1',30,1),(26,'19 18 19 19 19 9 1 1 1',2591,1),
                (16,'20 19 19 20 20 3 3 2 4',228,7)]:
 work.append((o,r,f'phase-test {n} shared-parity {p} full 0'))
def run(x):
 o,r,expected=x
 a=subprocess.check_output(['./rank7-generic-projection-distance-join',f'generic-{o}.cfg',*r.split()],text=True)
 l,z=a.strip().splitlines();t=z.split()
 assert l==expected and [t[1],*t[3:7],*t[8:12]]==r.split(),(x,a)
 print(o,r,l,flush=True)
with ThreadPoolExecutor(max_workers=2) as p:
 for _ in p.map(run,work):pass
print('Exact differential agreement on',len(work),'profiles.',flush=True)
