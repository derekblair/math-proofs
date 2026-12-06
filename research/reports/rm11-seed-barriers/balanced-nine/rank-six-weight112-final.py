from collections import Counter
import numpy as np
H=np.array([[(-1)**((a&x).bit_count()%2) for x in range(64)] for a in range(64)],dtype=int)
# First eight columns are the distinguished affine frequency 3-flat.
base=tuple(range(8))+(8,16,32)
B=1-2*((np.arange(1<<12)[:,None]>>np.arange(12))&1)
T=Counter()
for p in range(1,8):
 for a in (0,1):
    q=8*p+a
    if q in base:continue
    S=base+(q,)
    h=(B@H[list(S)]+1)%3-1
    W=abs(h@H)
    other=[i for i in range(8,64) if i not in S]
    good=np.isin(W[:,:8],(2,10)).all(1)&(W[:,list(S[8:])]==2).all(1)&(W[:,other]==6).all(1)
    W=W[good]
    for row in W:T[p.bit_count(),a,int((row[:8]==10).sum())]+=1
    print(p,a,len(W))
print(T)
assert not T
