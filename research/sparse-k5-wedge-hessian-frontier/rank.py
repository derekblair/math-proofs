import random
from pathlib import Path
from itertools import combinations
E=list(combinations(range(11),2));J={z:i for i,z in enumerate(combinations(E,2))}
def edge(a,b):return tuple(sorted((a,b)))
def row(a,c):
 assert len(a)==len(set(a))==10+int(not c) and all(0<=v<11 for v in a)
 ed=sorted(edge(u,v) for u,v in zip(a,a[1:]+(a[:1] if c else [])))
 assert len(ed)==len(set(ed))==10
 return sum(1<<J[z] for z in combinations(ed,2))
basis={}
def add(x):
 while x:
  i=x.bit_length()-1
  if i not in basis:basis[i]=x;return True
  x^=basis[i]
 return False
if __name__=='__main__':
 import sys
 if len(sys.argv)>1:
  a=list(range(11));r=random.Random(4171424)
  for j in range(3000):
   c=bool(j%2);r.shuffle(a);u=a[:10] if c else a[:]
   if add(row(u,c)):print('C' if c else 'P',*u)
   if len(basis)==1485:break
  assert len(basis)==1485
 else:
  for line in Path('RANK-WITNESS.txt').read_text().splitlines():
   c,*u=line.split();assert c in 'CP' and add(row(list(map(int,u)),c=='C'))
  assert len(basis)==len(J)==1485
  print('11-label explicit GF2 minor rank',len(basis))
