from itertools import product
from functools import lru_cache
from random import Random
R=Random(7137)

def signed(i,e,l):
    if e==i or l==i+1:return 1
    if e==i+1 or l==i:return -1
    return 0
states=[(e,l) for e in range(6) for l in range(6) if e!=l or e==5]
assert len(states)==31
scores=[sum(w*signed(i,e,l) for i,w in enumerate((1,2,2,1))) for e,l in states]
assert max(scores)==2
assert max(sum(w*signed(i,e,5) for i,w in enumerate((1,2))) for e in (0,1,2,5))==1
assert max(sum(w*signed(i,5,l) for i,w in enumerate((2,1))) for l in (0,1,2,5))==1
print("finite certificate",len(states),max(scores))

def close(p):
    for i in range(len(p)):
      for j in range(len(p)):
        if p[j]>>i&1:p[j]|=p[i]
    return not any(p[i]>>i&1 for i in range(len(p)))

def count(p):
    n=len(p)
    @lru_cache(None)
    def f(s):
      if s==(1<<n)-1:return 1
      return sum(f(s|1<<i) for i,q in enumerate(p) if not(s>>i&1) and not(q&~s))
    return f(0)

def trial(k,m,mode):
    n=k+m; M=(1<<k)-1; p=[0]*n; lo=[]; hi=[]
    for j in range(m):
      miss=R.choice([0,1<<R.randrange(k),M])
      comp=M^miss
      sign=R.randrange(2) if mode==2 else mode
      lo.append(comp if not sign else 0);hi.append(comp if sign else 0)
      if sign:p[k+j]|=comp
      else:
        for a in range(k):
          if comp>>a&1:p[a]|=1<<(k+j)
    for i in range(m):
      for j in range(m):
        if lo[i]&hi[j]:p[k+j]|=1<<(k+i)
    seq=list(range(m));R.shuffle(seq)
    for ii,i in enumerate(seq):
      for j in seq[ii+1:]:
        if not(hi[i]&~hi[j] or lo[j]&~lo[i]) and R.random()<.25:p[k+j]|=1<<(k+i)
    if not close(p):return None
    if any(p[a]&M for a in range(k)):return None
    for j in range(m):
      if p[k+j]&M!=hi[j] or sum((1<<a) for a in range(k) if p[a]>>(k+j)&1)!=lo[j]:return None
    N=count(p);assert N>0
    for a in range(k):
      for b in range(a+1,k):
        q=p[:];q[b]|=1<<a
        A=count(q)
        if N<=3*A<=2*N:return True
    return False

for k,mode in ((3,0),(3,1),(5,2)):
    done=0
    while done<500:
        b=trial(k,R.randrange(1,8),mode)
        if b is None:continue
        assert b, (k,mode)
        done+=1
    print("exact DP random sunflower",k,mode,done)
