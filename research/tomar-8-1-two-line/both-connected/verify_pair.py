"""Independent semantic checker for a finite two-connected line witness."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import json
def check(input):
 T=list(map(tuple,input['T'])); V=list(map(tuple,input['labels'])); N=list(map(tuple,input['normals'])); R=input['cert']
 P=set(range(27)); all_points=set(t for t in product(range(3),repeat=3) if next((a for a in t if a),0)==1)
 assert set(V)==all_points and len(V)==13
 assert len(N)==2 and N[0]!=N[1] and all(n in all_points for n in N)
 L=[{j for j,v in enumerate(V)if sum(a*b for a,b in zip(v,n))%3==0}for n in N]
 assert all(len(l)==4 for l in L) and len(L[0]&L[1])==1
 assert len(T)==len(set(T))==117 and all(len(t)==3 and t[0]<t[1]<t[2] for t in T)
 F=Counter(p for b in T for p in combinations(b,2))
 assert F==Counter(combinations(range(27),2))
 for b in range(0,117,9):assert set().union(*map(set,T[b:b+9]))==P
 for h,r in enumerate(R):
  assert len(r)==9
  assert Counter(i for s in r for i in s)==Counter(i for i in range(117)if i//9 not in L[h])
  for s in r:
   assert len(s)==9 and {i//9 for i in s}==set(range(13))-L[h]
   assert set().union(*map(set,[T[i]for i in s]))==P
 hist=Counter(len(set(u)&set(v))for u,v in product(*R))
 assert hist==Counter({1:54,0:27})
 comp=[]
 for l in L:
  point={0}
  for k in range(27):
   for i,t in enumerate(T):
    if i//9 in l and any(p in point for p in t):point.update(t)
  assert point==P
  comp.append(len(point))
 witness=set(input['nonaffine_seed']); sizes=[len(witness)]
 for trace in input['trace']:
  q={p for t in T if len(witness.intersection(t))>=2 for p in t}-witness
  assert sorted(q)==trace
  witness.update(q);sizes.append(len(witness))
 assert witness==P and input['nonaffine_seed']==[0,1,9]
 return sorted(map(sorted,L)), sorted(hist.items()), comp, sizes

if __name__=='__main__':
 from copy import deepcopy
 D=json.loads(Path('PAIR-CONNECTED.json').read_text())
 print('PASS',check(D))
 for k in range(5):
  E=deepcopy(D)
  if k==0:E['normals'][1]=E['normals'][0]
  if k==1:E['T'][1]=E['T'][0]
  if k==2:E['cert'][0][1]=E['cert'][0][0]
  if k==3:E['trace'][0]=[]
  if k==4:E['cert'].reverse()
  try:check(E)
  except AssertionError:print('rejected damaged control',k)
  else:raise AssertionError('damaged data accepted')
