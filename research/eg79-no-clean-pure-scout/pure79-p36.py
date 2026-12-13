from itertools import combinations_with_replacement
from collections import Counter
W=tuple(''.join(map(str,w)) for w in combinations_with_replacement(range(3),3))
I=tuple(tuple(w.count(str(i)) for i in range(3)) for w in W)
def enum(slots,n=27,i=0,C=()):
 if i==len(W):
    if n==0 and slots==(0,0,0):yield dict(zip(W,C))
    return
 if sum(slots)!=3*n:return
 v=I[i];hi=min([n]+[x//c for x,c in zip(slots,v) if c])
 for x in range(hi+1):yield from enum(tuple(a-x*b for a,b in zip(slots,v)),n-x,i+1,C+(x,))
stats=Counter()
for p3 in range(7):
 for p2 in range(10):
    p1=18-2*p2-3*p3;p0=33-p1-p2-p3
    if min(p1,p0)<0:continue
    for q in enum((3*p0,2*p1,p2)):
      stats['raw']+=1
      H=q['012']+q['022'];M=2*q['002']+q['011'];z=q['000'];u=q['001']
      if 3*z>2*H or 3*z+u>2*(M+H):continue
      stats['weak_guards']+=1
      print((p0,p1,p2,p3),{w:n for w,n in q.items() if n})
print(dict(stats))
