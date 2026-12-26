from itertools import product
from pathlib import Path
import sys,json,subprocess
name=sys.argv[1];cfg=Path(f'{name}.cfg');masks=tuple(int(x,16) for x in cfg.read_text().splitlines()[0].split())
seen={}
for m in sorted(set(masks)):
 p=Path(f'generic-hist-{m:08x}.txt')
 if not p.is_file():
    raw=subprocess.check_output(['./rank7-generic-hist',f'{m:x}'],text=True)
    p.write_text(raw)
 table={}
 for line in p.read_text().splitlines():
    t=line.split();table[int(t[1])]={int(s.split(':')[0]) for s in t[2:]}
 assert set(table)==set(range(5))
 seen[m]=table
groups=[tuple(i for i,v in enumerate(masks) if v==m) for m in set(masks)]
def canon(a,reverse=False):
 b=list(a)
 for g in groups:
  for j,v in zip(g,sorted((a[i] for i in g),reverse=reverse)):b[j]=v
 return tuple(b)
D=[{(0,0,0,0,0)}]+[set() for _ in range(15)]
for e in range(1,16):
 for s in range(1,16):
  active=s.bit_count();step=3 if active==1 else active-1
  if e<step:continue
  for k,*a in D[e-step]:
   y=tuple(a[i]+1-(s>>i&1) for i in range(4))
   D[e].add((k+1,*canon(y)))
def minimum(w,m):
 t=m.bit_count()
 if not w:return 2*t
 return next(d for d in range(15) if d%3==(2*w-t)%3 and (d not in seen[m] or w in seen[m][d]))
out={}
for q in range(21,5,-1):
 weights={(q-a,q-b,q-c,q-d) for m,a,b,c,d in D[21-q] if m<=q}
 modes=[]
 for w in sorted(weights):
  lim=[minimum(x,m) for x,m in zip(w,masks)]
  for ex in product(range(1+(12-sum(lim))//3),repeat=4):
   k=tuple(a+3*b for a,b in zip(lim,ex))
   if sum(k)>12:continue
   if any(w[i]==w[j] and k[i]<k[j] for g in groups for i,j in zip(g,g[1:])):continue
   modes.append((q,*w,*k))
 out[q]=modes
 Path(f'{name}-q{q}.cases').write_text(''.join(' '.join(map(str,m))+'\n' for m in modes))
print(name,'number of profiles',[(q,len(v)) for q,v in out.items()])
