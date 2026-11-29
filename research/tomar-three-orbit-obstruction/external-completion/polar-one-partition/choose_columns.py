from collections import defaultdict
from itertools import combinations
from pathlib import Path
from sys import argv
L=[]
for line in Path('columns.txt').read_text().splitlines():
 if line.startswith('COLUMN '):
  nums=list(map(int,line.split()[1:])); assert len(nums)==10
  mask,*vec=nums; L.append((mask,tuple(sorted(vec))))
masks=sorted({m for m,v in L})
assert len(masks)==13 and len(L)==1755
assert {(i,j):sum(bool(m>>i&1 and m>>j&1) for m in masks) for i,j in combinations(range(13),2)}=={(i,j):1 for i,j in combinations(range(13),2)}
print('PASS masks form S(2,4,13); 13 mask groups x 135')
inc=defaultdict(list); overlap=defaultdict(list)
for k,(m,v) in enumerate(L,1):
 for x in v: inc[m,x].append(k)
 for a,b in combinations(v,2):overlap[a,b].append(k)
assert len(inc)==13*81 and all(len(z)==15 for z in inc.values())
def pairwise(group):
 for i,j in combinations(group,2):yield (-i,-j)
clauses=set()
for group in inc.values():
 clauses.add(tuple(group));clauses.update(pairwise(group))
for group in overlap.values():clauses.update(pairwise(group))
with open('choose.cnf','w') as f:
 print('p cnf',len(L),len(clauses),file=f)
 for c in sorted(clauses):print(*c,'0',file=f)
print('CNF',len(L),len(clauses))
