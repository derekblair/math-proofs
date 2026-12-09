import itertools, sys
from pathlib import Path
p=int(sys.argv[1]) if len(sys.argv)>1 else 0
line=int(sys.argv[2]) if len(sys.argv)>2 else 0
w=set(map(int,Path('codes.txt').read_text().splitlines()[line].split()))
assert len(w)==20 and sum(x.bit_count()%2 for x in w)==10
assert all((x^y).bit_count()>=3 for x,y in itertools.combinations(w,2))
left=[x for x in range(256) if x.bit_count()%2==p and x not in w]
right=[y for y in range(256) if y.bit_count()%2!=p]
id={x:i+1 for i,x in enumerate(left)}
clauses=[[1]]
for y in right:
 n=[(id[y^(1<<i)],(-1)**((y&((1<<i)-1)).bit_count()%2)) for i in range(8) if y^(1<<i) in id]
 allow={0} if y in w else {-3,3} if len(n)==7 else {-4,-2,2,4}
 assert (len(n)==8 if y in w else 7<=len(n)<=8)
 for s in itertools.product((-1,1),repeat=len(n)):
  if sum(a*b for a,(_,b) in zip(s,n)) not in allow:
   clauses.append([-a*x for a,(x,_) in zip(s,n)])
Path('sat-vars.txt').write_text(' '.join(map(str,left))+'\n')
with Path('star.cnf').open('w') as f:
 f.write(f'p cnf {len(left)} {len(clauses)}\n')
 for c in clauses:f.write(' '.join(map(str,c))+' 0\n')
