"""Enumerate only canonical height-three twin-free orders with no separator."""
from collections import Counter
from itertools import combinations
from survey import exact, classify

def residual(m,s):
    C=(2*s+1)//3
    for a in range(max(2,m-1-C),m):
      for b in range(a,min(m-1,C+2)+1):
        pool=[(l,r) for l in range(2,a+1) for r in range(b,m)]
        for mids in combinations(pool,s):
          L=Counter(l for l,r in mids);R=Counter(r for l,r in mids)
          if a not in L or b not in R:continue
          if any(not L[i] for i in range(2,b)) or any(not R[i] for i in range(a+1,m)):continue
          mustL={i for i in range(2,m+1) if i not in L or i<b and L[i]==1}
          mustR={i for i in range(1,m) if i not in R or i>a and R[i]==1}
          if any(i+1 in mustL for i in range(2,b-1) if i in mustL):continue
          if any(i+1 in mustR for i in range(a+1,m-1) if i in mustR):continue
          fixed=[(1,r) for r in mustR]+[(l,m) for l in mustL]
          opt=[(1,r) for r in R if r not in mustR]+[(l,m) for l in L if l not in mustL]+[(1,m)]
          for mask in range(1<<len(opt)):
            A=sorted(fixed+list(mids)+[x for i,x in enumerate(opt) if mask>>i&1])
            if all(r<L0 for (_,r),(L0,_) in zip(A,A[1:])):continue
            if not classify(A,m):
              yield A

if __name__=='__main__':
  for s in range(1,9):
    for m in range(3,2*((2*s+1)//3)+4):
      n=0
      for A in residual(m,s):
        w=exact(A)
        if w is None:raise ValueError((s,m,A))
        print(s,m,'witness',A,w,flush=True)
        n+=1
      if n:print(s,m,'count',n,flush=True)
    print('complete',s,flush=True)
