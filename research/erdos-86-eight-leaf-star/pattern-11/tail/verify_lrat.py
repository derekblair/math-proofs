"""Check the positive-hint unit-propagation fragment of textual LRAT."""
import sys
import gzip
from pathlib import Path

cnf,proof=map(Path,sys.argv[1:])
with cnf.open() as f:
 h=f.readline().split()
 assert h[:2]==['p','cnf']; n,m=map(int,h[2:])
 base=[list(map(int,l.split())) for l in f if l.strip()]
 assert len(base)==m and all(c[-1]==0 and all(0<abs(x)<=n for x in c[:-1]) for c in base)
 db={i:c[:-1] for i,c in enumerate(base,1)}
high=m; added=deleted=0; empty=False
with (gzip.open(proof,"rt") if proof.suffix==".gz" else proof.open()) as f:
 for line in f:
  p=line.split(); i=int(p[0])
  if p[1]=='d':
   assert i==high and p[-1]=='0'
   for j in map(int,p[2:-1]):
    assert j in db
    del db[j]; deleted+=1
   continue
  assert not empty
  assert i>high
  p=list(map(int,p[1:]))
  q=p.index(0); c=p[:q]; hints=p[q+1:-1]
  assert p[-1]==0 and hints and all(j>0 for j in hints) and all(0<abs(x)<=n for x in c)
  vals=set(-x for x in c); contradiction=False
  assert not any(-x in vals for x in vals)
  for j in hints:
   cl=db[j]
   assert not any(x in vals for x in cl)
   unassigned=[x for x in cl if -x not in vals]
   if not unassigned:
    assert j==hints[-1]
    contradiction=True
    break
   assert len(unassigned)==1
   vals.add(unassigned[0])
  assert contradiction
  db[i]=c; high=i; added+=1
  empty=not c
assert empty
print(cnf.name, 'verified RUP additions',added,'deletions',deleted)
