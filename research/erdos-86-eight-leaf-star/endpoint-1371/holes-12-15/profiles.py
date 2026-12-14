"""Exact moment and signed-neighbor necessary conditions at 1371."""
from collections import Counter
from functools import lru_cache
from itertools import product

A=(0,1,4,5,6,7,8)
delta={t:(t-2)*(t-3)//2 for t in A}
z={t:(t-2-(t%2))//2 for t in A}

def vectors(ts,b):
    if not ts:
        if b==0:yield ()
        return
    t,*rest=ts
    for ct in range(b//delta[t]+1):
        for v in vectors(rest,b-ct*delta[t]):yield (ct,)+v

def profiles(i,j):
    k=i+j; E=347-k; S=1792-5*347-3*k+2*i
    if S<0 or 6*E>2048-8*i:return []
    base=(9*k-91)//2-5*i
    out=[]
    for v in vectors(A,S//2):
        C=base+sum(a*z[t] for a,t in zip(v,A))
        odd=8*j-2*C
        d=dict(zip(A,v))
        d[3]=odd-sum(v[b] for b,t in enumerate(A) if t%2)
        d[2]=128-i-odd-sum(v[b] for b,t in enumerate(A) if not t%2)
        if C>=0 and C%2==0 and min(d.values())>=0 and sum(t*c for t,c in d.items())==E:
            out.append((C,tuple(d[t] for t in range(9))))
    return out

@lru_cache(None)
def fits(t,others):
    anomaly=tuple((x,others[x]) for x in A if others[x])
    q=t%2 # at least this many hole neighbors since occupied field parity is q.
    for cs in product(*(range(-min(v,8),min(v,8)+1) for x,v in anomaly)):
        # a,b signed counts of normal 2,3 neighbors. Comparison with total
        # degree yields a sound local necessary condition with no spin search.
        c=sum(cs); w=sum(x*y for (x,n),y in zip(anomaly,cs))
        b=8-2*t+2*c-w
        a=t-c-b
        if abs(a)<=others[2] and abs(b)<=others[3] and abs(a)+abs(b)+sum(map(abs,cs))+q<=8:
            return True
    return False

for k in range(17,28,2):
 for i in range(1,k//2+1):
    j=k-i
    p,r=profiles(i,j),profiles(j,i)
    if not p or not r:continue
    out=[]
    for (c,a),(d,b) in product(p,r):
        if all(not a[t] or fits(t,b) for t in range(9)) and all(not b[t] or fits(t,a) for t in range(9)):
            out.append((c,d,a,b))
    print(k,(i,j),'moment',len(p)*len(r),'coupled',len(out),
          'pressures',sorted({(c,d) for c,d,_,_ in out}))
