from pathlib import Path
import json
from math import comb
N=15
r=[0,1]
for n in range(2,N+1):
 E=[1]+[0]*(n-1)
 for d in range(1,n):
  F=[0]*n
  for m,s in enumerate(E):
   for k in range((n-1-m)//d+1): F[m+k*d]+=s*comb(r[d]+k-1,k)
  E=F
 r.append(E[-1])
free=r[N]-sum(r[i]*r[N-i] for i in range(1,8))
assert free==7741
seen=set()
for l in range(2,15):
 for line in Path(f'SK{l}.txt').read_text().splitlines():
  v=list(map(int,line.split()));assert len(v)==28
  ed={tuple(sorted((v[i],v[i+1]))) for i in range(0,28,2)}
  assert len(ed)==14 and all(0<=i<j<15 for i,j in ed)
  A=[[] for _ in range(15)]
  for i,j in ed:A[i].append(j);A[j].append(i)
  T=[0]; S=set(T)
  for i in T:
   for j in A[i]:
    if j not in S:S.add(j);T.append(j)
  assert len(S)==15 and sum(len(a)==1 for a in A)==l
  def word(v,p):return '('+''.join(sorted(word(w,v) for w in A[v] if w!=p))+')'
  x=min(word(v,-1) for v in range(15))
  assert x not in seen;seen.add(x)
assert len(seen)==free
remain=0; canonical=set()
for l in range(6,13):
 x=Path(f'M27-L{l}.log').read_text().splitlines()[-1].split()
 assert x[0]=='COMPLETE'; shape,m,g,d,new=map(int,x[1:])
 assert m==g+d+new and shape==len(Path(f'SK{l}.txt').read_text().splitlines())
 a=Path(f'M27-L{l}-SCORE-REPAIR.log').read_text().split()
 n,f,s,u,k=map(int,a[1:]);assert n==new and n==f+s+u
 h=json.loads(Path(f'M27-L{l}-H7.log').read_text())
 assert h['raw']==u and h['distinct']==h['open']+sum(x[0] for x in h['acc'].values())
 L=[json.loads(x) for x in Path(f'M27-L{l}-H7-OPEN.ndjson').read_text().splitlines()]
 remain+=len(L); assert len(L)==h['open']
 for x in L:assert x['key'] not in canonical;canonical.add(x['key'])
assert remain==41
w=json.loads(Path('B15-LIFTS49-H7.log').read_text())
assert w==dict(gated=True,actual=49,wanted=41,globalInternalPolarityAndRoot=1230,canonicalMarked=519,passes=519,H={'3':301,'4':189,'5':26,'6':3},checks=2124,open=0)
assert Path('B15-LIFTS49-H7-OPEN.ndjson').stat().st_size==0
assert 206500063-9169973==197330090
print('ACTUAL-HOST49-D18-INCLUDING-ALL-1PLUS15-PASS',remain,1230,519,197330090)
