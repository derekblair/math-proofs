#!/usr/bin/env python3
import json,itertools,random,sys
from collections import Counter
a=[sum((x&d).bit_count()%2 for x in (0,1,2,4,8,16,32,64,57,86,115,124)) for d in range(128)]
sub=[sum(1<<i for i in I) for s in (2,4) for I in itertools.combinations(range(9),s)]
def xor(xs):
 z=0
 for x in xs:z^=x
 return z
def add(rows,r,h):
 while r:
  i=r.bit_length()-1
  if i not in rows:rows[i]=(r,h);return True
  u,v=rows[i];r^=u;h^=v
 return not h
def cut(d):
 bits=[(d>>i)&1 for i in range(7)]
 return sum((bits[i]&bits[j])<<k for k,(i,j) in enumerate((i,j) for i in range(7) for j in range(i,7)))
C=[cut(d) for d in range(128)]
# For a B of odd size and xor 0: b is even; b/2 mod2 is quadratic
# by the parity of binomial(b,2), a sum of pair products of linear forms.
# Exact controls against arbitrary odd-sized binary supports.
rng=random.Random(407201)
for _ in range(160):
 B=rng.sample(range(128),19)
 g=xor(B); B=[x^g for x in B]
 assert xor(B)==0
 R={}
 for d in range(128):
  signs=[(d&x).bit_count()%2 for x in B]
  b=sum(signs)
  assert b%2==0 and sum(i*j for i,j in itertools.combinations(signs,2))%2==b//2%2
  assert add(R,C[d],b//2%2)
print('quadratic identity and elimination controls',160*128)
result=Counter()
rank=Counter()
kept=[]
for line in open(sys.argv[1]):
 r=json.loads(line);P=r['projected'];labels=[u for u in range(512) if all((u&m).bit_count()%2==q for m,q in r['rows'])]
 assert len(labels)==2 and labels[0]^labels[1]==511
 u=labels[0]
 possible=[0]*128
 for s in sub:
  d=xor(P[i] for i in range(9) if s>>i&1)
  possible[d]|=1<<((s&u).bit_count()%2)
 R={}
 for d in range(1,128):
  good=[b for b in range(0,20,2) if all(
    (m:=min(w,31-w))>=12 and (m!=12 or possible[d]>>i&1)
     for i,w in enumerate([a[d]+b,a[d]+19-b]))]
  if not good:result['empty interval']+=1;break
  q={b//2%2 for b in good}
  if len(q)==1 and not add(R,C[d],q.pop()):result['quadratic obstruction']+=1;break
 else:
  result['retained']+=1
  rank[len(R)]+=1
  kept.append(r)
print(dict(result), 'retained quadratic ranks', sorted(rank.items()))
assert result=={'retained':88,'quadratic obstruction':9}
if len(sys.argv)>2:
 with open(sys.argv[2],'w') as f:
  for r in kept: print(json.dumps(r,separators=(',',':')),file=f)
