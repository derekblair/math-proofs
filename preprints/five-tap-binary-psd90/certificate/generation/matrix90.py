from itertools import permutations,product
from collections import defaultdict
from pathlib import Path
import hashlib,json,math
txt=Path('table90.txt').read_text()
assert hashlib.sha256(txt.encode()).hexdigest()=='a82ca8ecdff0d522e65a50bd9e249c548621baeb8e44999e09a2e58988182bc2'
T=dict((s,int(t)) for s,t in (p.split(':') for p in txt.split()))
assert len(T)==88
W=sorted(set(x for u in ((1,0,0,0,0),(1,1,-1,0,0),(2,-1,0,0,0),(1,1,1,-1,-1),(1,1,1,-2,0),(1,1,1,1,-3)) for x in permutations(u)))
n=len(W);assert n==90
def key(u,v):
 return min(''.join(sorted(chr(97+x+3)+chr(97+y+3) for x,y in zip(u,v))),''.join(sorted(chr(97+y+3)+chr(97+x+3) for x,y in zip(u,v))))
keys={key(u,v)for u in W for v in W}
assert keys==set(T)
Q=[[T[key(u,v)] for v in W]for u in W]
assert Q==[list(r)for r in zip(*Q)]
witness={}
for a,b,c,d in product(range(5),repeat=4):
    v=tuple(int(a==i)-int(b==i)+2*(int(c==i)-int(d==i))for i in range(5))
    witness[v]=((a,c),(b,d))
f=defaultdict(int);members=defaultdict(list)
for i,u in enumerate(W):
 for j,v in enumerate(W):
  d=tuple(x-y for x,y in zip(u,v));f[d]+=Q[i][j];members[d].append((i,j))
diffs=sorted(f)
assert len(diffs)==1291
bad=[d for d in diffs if d not in witness]
assert len(bad)==930 and all(f[d]==0 for d in bad)
assert f[(0,)*5]==900000 and sum(f.values())==23822200
# Approximate Cholesky is solely witness generation. Every residual is an exact Python integer.
scale=10**9;delta=7699650394
L=[[0.0]*n for _ in range(n)]
for i in range(n):
 for j in range(i+1):
  v=scale*Q[i][j]-(delta if i==j else 0)-sum(L[i][k]*L[j][k] for k in range(j))
  if i==j:
   assert v>0
   L[i][j]=math.sqrt(v)
  else:L[i][j]=v/L[j][j]
U=[[round(x) for x in r]for r in L]
err=max(abs(scale*Q[i][j]-sum(U[i][k]*U[j][k] for k in range(n))-(delta if i==j else 0))for i in range(n)for j in range(n))
assert n*err<=delta
di={d:i for i,d in enumerate(diffs)}
X=dict(W=W,Q=Q,U=U,scale=scale,delta=delta,c=err,diffs=diffs,idx=[[di[tuple(x-y for x,y in zip(u,v))]for v in W]for u in W],members=[members[d] for d in diffs],witness=[witness.get(d)for d in diffs],bad=[di[d]for d in bad],zero=di[(0,)*5],mass=sum(f.values()),zeroMass=f[(0,)*5])
out=json.dumps(X,separators=(',',':'));Path('matrix90.json').write_text(out)
print('W',n,'keys',len(T),'diff',len(diffs),'bad',len(bad),'zero',X['zero'],'mass',X['mass'],'f(0)',X['zeroMass'],'scale',scale,'delta',delta,'err',err,'n*err',n*err,'max U bits',max(abs(v).bit_length()for r in U for v in r),'sha',hashlib.sha256(out.encode()).hexdigest())
