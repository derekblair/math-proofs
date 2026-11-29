"""Verify and group the 675 logged six-old survivors by exact relabelings."""
from itertools import permutations, combinations
from collections import Counter
from pathlib import Path
import sys
E=list(combinations(range(6),2))
idx={e:i for i,e in enumerate(E)}
P=[]
for p in permutations(range(6)):
    image=[idx[tuple(sorted((p[i],p[j])))] for i,j in E]
    inv=tuple(p.index(i) for i in range(6))
    P.append((inv,image))
D=Counter()
rows=set()
for l in Path(sys.argv[1]).read_text().splitlines():
    if not l.startswith('W '):
        assert l=='6 9 0 29125632 675'
        continue
    n,delta,cap,M,*t=map(int,l.split()[1:])
    assert (n,delta,cap)==(6,9,3) and len(t)==6
    assert (M,*t) not in rows
    rows.add((M,*t))
    bits=[i for i in range(15) if M>>i&1]
    D[min((sum(1<<image[i] for i in bits),tuple(t[x] for x in inv)) for inv,image in P)]+=1
V={
    (615,(3,3,3,3,0,8)):30,(615,(3,3,3,3,1,7)):30,
    (615,(3,3,3,3,2,6)):30,(615,(3,3,3,4,0,7)):120,
    (623,(4,3,3,3,1,7)):120,(623,(4,3,3,3,8,0)):120,
    (4061,(4,4,7,3,3,3)):60,(5872,(1,3,3,3,3,8)):30,
    (5873,(8,4,3,3,3,1)):120,(16383,(5,5,5,5,4,4)):15,
}
assert D==V and len(rows)==675
for (M,t),c in sorted(D.items()):
    print(M,','.join(map(str,t)),c)
print('675 weighted rows in 10 exact relabeling orbits')
