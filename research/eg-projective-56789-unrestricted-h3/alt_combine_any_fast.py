from ast import literal_eval as L
from itertools import product
import json
from collections import Counter,defaultdict
A=L(open('alt3.log').readlines()[-1]);S=set()
D={(7,4):'B',(8,3):'O',(9,2):'N',(9,3):'M'}
for K,v in A:
 k=L(K)
 if k[0]=='edgeword':
  _,tt,h,t=k
  x=''.join(D[y] for y in tt)
  S.add((x,h,t))
def edge(i):return tuple(sorted((i%6,(i+2)%6)))
pre=defaultdict(list)
for r in product('BONM',repeat=6):
 x=''.join(r)
 for f in product((0,1),repeat=6):
  if any(r[i]=='N' and f[i-1]+f[i]>1 for i in range(6)):continue
  t=[f[i]+i%2 for i in range(6)]*2
  req=sum(1<<i for i in range(6) if (''.join((r+r)[i:i+3]),i%2,tuple(t[i:i+2])) not in S)
  pre[req].append((x,f))
cnt=Counter(); eligible={}; memo={}
for J,R in json.load(open('wheel6_regions.json')):
 key=tuple(map(tuple,J))
 if key in eligible:continue
 have=sum(1<<i for i in range(6) if edge(i) in key)
 if have not in memo:
  allowed=defaultdict(set)
  for req,vals in pre.items():
   if req&~have:continue
   for x,f in vals:allowed[x].add(f)
  memo[have]=allowed
 allowed=memo[have]
 if allowed:
  eligible[key]=allowed
  cnt[len(J),'types']+=len(allowed)
  cnt[len(J),'words']+=sum(map(len,allowed.values()))
 else:eligible[key]={}
print(cnt)
print('active maps',sum(bool(eligible[tuple(map(tuple,J))]) for J,R in json.load(open('wheel6_regions.json'))))
json.dump([(J,[(X,sorted(V)) for X,V in sorted(B.items())]) for J,B in eligible.items() if B],open('h3_unrestricted_fast.json','w'))
