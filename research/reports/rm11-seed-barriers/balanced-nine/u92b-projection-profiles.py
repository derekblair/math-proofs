from itertools import product
D=[{(0,0,0,0,0)}]+[set() for _ in range(16)]
for e in range(1,17):
  for s in range(1,16):
    b=s.bit_count()
    k=3 if b==1 else b-1
    if k>e:continue
    for m,*x in D[e-k]:
      y=[x[j]+(1-(s>>j&1)) for j in range(4)]
      D[e].add((m+1,y[0],*sorted(y[1:])))
from pathlib import Path
from pathlib import Path
low=[]
for j in (0,1):
  d={}
  for line in Path(f"u92b-projection-hist-{j}.log").read_text().splitlines():
    t=line.split();d[int(t[1])]={int(x.split(':')[0]) for x in t[2:]}
  assert set(d)==set(range(5));low.append(d)
def mincost(w,j):
  if w==0:return 12 if j==0 else 20
  return next(d for d in range(15) if d%3==(2*w-(6 if j==0 else 10))%3 and (d not in low[j] or w in low[j][d]))
for q in range(21,5,-1):
  ws={(q-a,q-b,q-c,q-d) for m,a,b,c,d in D[21-q] if m<=q}
  cases=[]
  for w in sorted(ws):
    mins=[mincost(a,min(j,1)) for j,a in enumerate(w)]
    for ex in product(range(1+(12-sum(mins))//3),repeat=4):
      k=tuple(x+3*y for x,y in zip(mins,ex))
      if sum(k)>12 or any(w[i]==w[i+1] and k[i]<k[i+1] for i in (1,2)): continue
      cases.append((q,*w,*k))
  print(q,len(ws),len(cases),cases)
  open(f'q{q}-u92b-explore.txt','w').write(''.join(' '.join(map(str,x))+'\n' for x in cases))
