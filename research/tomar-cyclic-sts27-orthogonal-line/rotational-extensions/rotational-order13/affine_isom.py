from itertools import combinations,product
from pathlib import Path
import sys,json
P=Path(sys.argv[1]); T=[tuple(map(int,s.split()))for s in P.read_text().splitlines()]
m=int(sys.argv[2]); F={(x,y):z for t in T for x,y,z in (t,(t[0],t[2],t[1]),(t[1],t[2],t[0]))}
f={26:(0,0,0),0:(1,0,0)}
def closure():
 while True:
  a=len(f)
  for x,y in combinations(sorted(f),2):
   z=F[x,y]
   im=tuple((-v-w)%3 for v,w in zip(f[x],f[y]))
   if z in f:assert f[z]==im
   else:f[z]=im
  if len(f)==a:break
closure();assert len(f)==3
f[min(set(range(27))-set(f))]=(0,1,0);closure();assert len(f)==9
f[min(set(range(27))-set(f))]=(0,0,1);closure();assert len(f)==27
V=set(product(range(3),repeat=3));assert set(f.values())==V
for x,y,z in T:assert all((a+b+c)%3==0 for a,b,c in zip(f[x],f[y],f[z]))
def normalize(v):
 return tuple(next(i for i in v if i)*x%3 for x in v)
def dr(t):
 return normalize(tuple((a-b)%3 for a,b in zip(f[t[0]],f[t[1]])))
def dot(v,q):return sum(a*b for a,b in zip(v,q))%3
dirs=[{dr(t)for t in T[9*j:9*j+9]}for j in range(13)]
assert all(len(d)==1 for d in dirs)
dirs=[next(iter(d))for d in dirs]
assert set(dirs)=={v for v in V if next((a for a in v if a),0)==1}
n=[q for q in V if next((a for a in q if a),0)==1 and all((dot(q,d)==0)==bool(m>>j&1)for j,d in enumerate(dirs))]
assert len(n)==1
normals=sorted(v for v in V if next((a for a in v if a),0)==1)
mask_sets={sum(1<<j for j,d in enumerate(dirs)if dot(q,d)==0) for q in normals}
orbit={sum(1<<((j+r)%13)for j in range(13)if m>>j&1)for r in range(13)}
assert len(mask_sets)==13 and orbit==mask_sets
print('PASS explicit isomorphism to AG(3,3) with affine direction resolution; line normal',n[0],file=sys.stderr)
print(json.dumps(dict(img=[f[i]for i in range(27)],directions=dirs,normal=n[0],normals=normals),separators=(',',':')))
