from pathlib import Path
from collections import Counter
from statistics import median
breaks=Path('breaks.txt').read_text().splitlines()
seen=set();state=Counter();by_r=Counter();N=Counter();caps={}
for line in Path('REPLAY.log').read_text().splitlines():
 k,g,m,r,s,n,c,u,w=line.split();k,m,r,n,c,u=map(int,(k,m,r,n,c,u))
 assert g==breaks[k] and int(g[m])==r and (g.count('6')==0 or g.count('6')==1 and r==6)
 assert (k,m) not in seen;seen.add((k,m))
 state[s]+=1;by_r[r,s]+=1;N[s]+=n
 if s=='survives':
  assert len(w)==15 and w.count('Z')==1 and w[m]=='Z' and c==1 and u>=1
  sizes=dict(zip('5679XYZ',(5,6,7,9,10,11,12)))
  assert all(2*int(d)<=sizes[x] and sizes[x]-2*int(d)!=1 for d,x in zip(g,w))
  caps.setdefault(r,[]).append(u)
 else:assert w=='-' and c==0
E={(i,m) for i,g in enumerate(breaks) for m,d in enumerate(g) if g.count('6')==0 or g.count('6')==1 and d=='6'}
assert seen==E and len(seen)==5478
print('statuses',sorted(state.items()))
print('by span and status',sorted(by_r.items()))
print('search nodes',sorted(N.items()))
for r,v in sorted(caps.items()):
 y=sorted(v);print('span',r,'independent domain product min median max',y[0],y[len(y)//2],y[-1])
