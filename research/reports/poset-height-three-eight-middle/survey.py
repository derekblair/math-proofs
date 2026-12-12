from collections import Counter,defaultdict
from itertools import combinations
from functools import cache

def canonical_orders(m,s):
  possible=[(l,r) for l in range(2,m) for r in range(l,m)]
  for mids in combinations(possible,s):
    a=max(l for l,r in mids);b=min(r for l,r in mids)
    if a>b:continue
    ls={l for l,r in mids};rs={r for l,r in mids}
    fixed=[(1,r) for r in range(1,m) if r not in rs]+[(l,m) for l in range(2,m+1) if l not in ls]
    opt=[(1,r) for r in rs]+[(l,m) for l in ls]+[(1,m)]
    for mask in range(1<<len(opt)):
      yield sorted(fixed+list(mids)+[a for j,a in enumerate(opt) if mask>>j&1])

def classify(A,m):
  L=defaultdict(set);R=defaultdict(set)
  for l,r in A:L[l].add(r);R[r].add(l)
  for l,ends in L.items():
    if any(r+1 in ends and len(L[r+1])==1 for r in ends):return True
  for r,starts in R.items():
    if any(l+1 in starts and len(R[l])==1 for l in starts):return True
  return False

def exact(A):
  n=len(A);B=(1<<n)-1
  pred=[sum(1<<i for i,(l,r) in enumerate(A) if r<L) for L,R in A]
  def actions(s):
    todo=B^s
    while todo:
      bit=todo&-todo;todo^=bit;j=bit.bit_length()-1
      if pred[j]&~s==0:yield bit,j
  @cache
  def back(s):
    if s==B:return 1
    return sum(back(s|bit) for bit,j in actions(s))
  total=back(0)
  F={0:1};C=[[0]*n for _ in A]
  for k in range(n):
    nxt=Counter()
    for s,f in F.items():
      for bit,i in actions(s):
        t=s|bit;nxt[t]+=f
        num=f*back(t)
        todo=B^t
        while todo:
          z=todo&-todo;todo^=z;C[i][z.bit_length()-1]+=num
    F=nxt
  assert F[B]==total
  return next(((A[i],A[j],c,total) for i,row in enumerate(C) for j,c in enumerate(row)
               if i<j and total<=3*c<=2*total),None)

if __name__=='__main__':
 for s in range(1,5):
  for m in range(3,2*((2*s+1)//3)+4):
   total=resid=0
   for A in canonical_orders(m,s):
    total+=1
    if all(r<L for (_,r),(L,_) in zip(A,A[1:])):continue
    if not classify(A,m):
      resid+=1
      cert=exact(A)
      if cert is None: raise ValueError((s,m,A))
   print(s,m,total,resid,flush=True)
