import numpy as np
from collections import defaultdict,Counter
from itertools import product,combinations_with_replacement
H=np.array([[(-1)**((a&x).bit_count()%2) for x in range(16)] for a in range(16)],dtype=int)
S=(0,1,2,4,8,15);O=tuple(a for a in range(16) if a not in S)
T=np.array(list(product((-1,0,1),repeat=6)),dtype=int)
v=(T@H[list(S)]+1)%3-1
W=v@H
D=defaultdict(set)
for f in W:
 d=tuple(abs(f[a]) for a in O)
 if not set(d)<={0,3,6}:continue
 m3=sum(1<<i for i,t in enumerate(d) if t==3);m6=sum(1<<i for i,t in enumerate(d) if t==6)
 D[m3].add(m6)
print('local valid',sum(np.isin(abs(f[list(O)]),(0,3,6)).all() for f in W),'masks',len(D))
C=Counter()
for m3,m6s in D.items():
 for L in combinations_with_replacement(sorted(m6s),4):
    if sum(x.bit_count() for x in L) != 10-m3.bit_count():continue
    if m3 | L[0] | L[1] | L[2] | L[3] != (1<<10)-1:continue
    C[m3.bit_count()]+=1

assert C=={10:1}
idx=np.flatnonzero((abs(W[:,list(O)])==3).all(1))
profiles=Counter((int((v[i]!=0).sum()),tuple(sorted(map(int,abs(W[i,list(S)]))))) for i in idx)
assert profiles=={(11,(1,1,1,1,1,9)):192,(15,(5,5,5,5,5,5)):32}
print('Exact clean-slice counts:',dict(profiles))
