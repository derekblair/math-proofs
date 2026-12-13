from pathlib import Path
from subprocess import Popen
import re, sys, time
L,H,N=map(int,sys.argv[1:4])
lg=sys.argv[4] if len(sys.argv)>4 else '15'
def cbrt(n):
  a=int(n**(1/3))
  while (a+1)**3<=n:a+=1
  while a**3>n:a-=1
  return a
roots=cbrt(L),cbrt(H)
bounds=[L]+[(roots[0]+(roots[1]-roots[0])*i//N)**3 for i in range(1,N)]+[H+1]
t=time.monotonic()
c=[]
for i,(a,b) in enumerate(zip(bounds,bounds[1:])):
  assert a<b
  o=Path(f'shard{i}.log').open('w')
  c.append((i,a,b,Popen(['./batch','batch',str(a),str(b-1),lg,'noncubes'],stdout=o,stderr=o),o))
tot={}
for i,a,b,p,o in c:
  assert p.wait()==0
  o.close()
  s=Path(f'shard{i}.log').read_text().splitlines()
  print(i,' ; '.join(s),flush=True)
  assert s and s[-1].startswith(f'L={a} X={b-1} ')
  for k in ('cube_full','ignored_cubes','candidates_after_wheel','perfect_square_or_cube','batch_tested','other_hits','forward_root_hits','reverse_root_hits'):
    tot[k]=tot.get(k,0)+int(re.search(fr'\b{k}=(\d+)',s[-1]).group(1))
assert tot['candidates_after_wheel']==tot['perfect_square_or_cube']+tot['batch_tested']
print('TOTAL',L,H,tot,flush=True)
print('seconds',time.monotonic()-t,flush=True)
