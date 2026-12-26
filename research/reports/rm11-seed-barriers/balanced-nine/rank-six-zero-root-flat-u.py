from collections import Counter
from itertools import combinations,product
import numpy as np
H=np.array([[(-1)**((a&x).bit_count()%2) for x in range(64)] for a in range(64)],dtype=int)
for k,d,s,t in ((6,2,4,14),(9,0,9,12)):
 counts=Counter()
 for r in range(1,min(6,k-1)+1):
    if 36%(64>>r):continue
    base=(0,)+tuple(1<<i for i in range(r))
    other=tuple(x for x in range(1<<r) if x not in base)
    for extra in combinations(other,k-r-1):
        S=base+extra
        v=np.ones((1<<len(extra),k),dtype=int)
        v[:,len(base):]=1-2*((np.arange(len(v))[:,None]>>np.arange(len(extra)))&1)
        u=(v@H[list(S)]+1)%3-1
        counts['normalized']+=len(u)
        u=u[(u!=0).sum(axis=1)==36]
        counts['weight']+=len(u)
        J=abs(u@H)
        good=((J==4).sum(1)==d)&((J==8).sum(1)==s)&((J==12).sum(1)==t)&((J==0).sum(1)==64-d-s-t)
        counts['valid']+=int(good.sum())
        if good.any():print('match',k,r,S,flush=True)
 print(k,counts,flush=True)
 assert not counts['valid']
 assert (counts['normalized'],counts['weight'])==({6:(23,10),9:(32464,6500)}[k])
