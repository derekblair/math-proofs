"""Compress role alignment comparisons under independent relabelling of the four directions in each fibre."""
from pathlib import Path
from itertools import permutations
from collections import Counter
from sys import argv,stderr
import json

def comp(p,q):return tuple(p[q[i]]for i in range(4))
def inv(p):return tuple(p.index(i)for i in range(4))
PP=list(permutations(range(4)))
want=[(1656,273564,648),(1656,293004,648),(1656,273564,648),(2430,439587,162)]
pattern=set()
def canon(X,Y):
 out=[]
 for A,B in ((X,Y),(Y,X)):
  for p,q in A:
   s,t=inv(p),inv(q)
   for re in PP:
    d=inv(re)
    conv=lambda r,v,w: comp(re,comp(comp(r,v),w))
    new=lambda L:tuple(sorted((conv(p,s,d),conv(q,t,d))for p,q in L))
    out.append((new(A),new(B)))
 return min(out)

for i,path in enumerate(argv[1:]):
 lines=Path(path).read_text().splitlines()
 rows=[x for x in lines if x.startswith('PAIR ')]
 other=Path(f'F3-NONSCALAR-ALIGN-CTRL-{i}.log').read_text().splitlines()
 assert Counter(rows)==Counter(x for x in other if x.startswith('PAIR '))
 d=[l.split()for l in lines if l.startswith('case ')]
 c,cp,n=want[i]
 assert len(d)==84 and all(s[-2:]==['capped','0']for s in d) and sum(int(s[9])for s in d)==c
 assert len(rows)==n and lines[-1]==f'pair candidates {cp} compatible {n}'
 U={}
 for r in rows:
  _,a,b,x,y=r.split()
  conv=lambda z:tuple(sorted(tuple(tuple(h)for h in u)for u in json.loads(z)))
  X,Y=conv(x),conv(y)
  assert all(p in PP and q in PP for p,q in X+Y) and set(X).isdisjoint(Y)
  if (X,Y) not in U:U[X,Y]=canon(X,Y)
 print('matrix',i,'nonsplit charts',c,'mask pairs tested',cp,'relaxed pairs',n,'canonical alignment pairs',len(set(U.values())),file=stderr)
 pattern.update(U.values())
print('''import Init.Data.Nat.Bitwise
namespace LinearPair
abbrev V := List Nat × List Nat
def disjoint (a b : List V) : Bool := a.all (fun w => !(b.contains w))
''')
for i,(A,B) in enumerate(sorted(pattern)):
 cv=lambda L:[tuple(list(p)for p in a)for a in L]
 print(f'theorem cannot_align_{i:02} : disjoint {cv(A)} {cv(B)} = true := by decide')
 print(f'#print axioms cannot_align_{i:02}')
print('end LinearPair')
print('all cases collapse to',len(pattern),'canonical alignment pairs',file=stderr)
