from itertools import combinations_with_replacement
from collections import Counter
W=tuple(''.join(map(str,w)) for w in combinations_with_replacement(range(3),3))
I=tuple(tuple(w.count(str(i)) for i in range(3)) for w in W)
def show(slots,n=24,i=0,counts=()):
    if i==len(W):
        if n==0 and slots==(0,0,0):yield dict(zip(W,counts))
        return
    if sum(slots)!=3*n:return
    v=I[i]; hi=min([n]+[x//c for x,c in zip(slots,v) if c])
    if i+1==len(W):
        if hi==n:yield from show(tuple(x-hi*c for x,c in zip(slots,v)),0,i+1,counts+(hi,))
        return
    for m in range(hi+1):
        yield from show(tuple(x-m*c for x,c in zip(slots,v)),n-m,i+1,counts+(m,))
def gaps(p,x):
    """Conservative pair-of-path count over every deficient mate type table."""
    base=[[] for _ in range(4)]
    for w,n in x.items():
        z=tuple(map(int,w))
        for c in z:base[c].extend([8-sum(z)+c]*n)
    cap=[c*p[c] for c in range(4)]
    for a in range(min(cap[1],cap[2])+1):
     for b in range(min(cap[1]-a,cap[3])+1):
      for c in range(min(cap[2]-a,cap[3]-b)+1):
       r=[0,cap[1]-a-b,cap[2]-a-c,cap[3]-b-c]
       if any(x%2 for x in r):continue
       X=[q[:] for q in base]
       for i in range(1,4):X[i].extend([5-i]*r[i])
       for i,j,n in [(1,2,a),(1,3,b),(2,3,c)]:
        X[i].extend([5-j]*n);X[j].extend([5-i]*n)
       lo=0;upper=[]
       for num,Q in zip(p,X):
        assert len(Q)==3*num
        if not num:continue
        m,k=divmod(sum(Q),num)
        val=(num-k)*m*m+k*(m+1)**2-sum(x*x for x in Q)
        assert val%2==0
        lo+=val//2;upper.extend(sorted(Q,reverse=True)[:num])
       hi=sum(i*v for i,v in enumerate(sorted(upper)))
       yield lo-hi
out=Counter(); escapes=[]
nbase=nmedium=0
for p3 in range(9):
 for p2 in range(13):
    p1=24-2*p2-3*p3
    p0=32-p1-p2-p3
    if min(p0,p1,p2,p3)<0:continue
    for x in show((3*p0,2*p1,p2)):
        nbase+=1
        z,b,r,t=(x[k] for k in ('000','001','012','022'))
        H=r+t
        M=2*x['002']+x['011']
        if 3*z>2*H or z>2*t:continue
        effective=max(0,3*z+b-2*H)
        if 5*effective>2*M:continue
        nmedium+=1
        p=(p0,p1,p2,p3)
        out[p]+=1
        vals=list(gaps(p,x));assert vals
        g=min(vals)
        if g<=0:escapes.append((p,g,{k:v for k,v in x.items() if v}))
print('degree profiles',nbase,'after guard and medium inequalities',nmedium)
print('survivors by line profile',sorted(out.items()))
print('signed pair-count escapes:',len(escapes))
for row in sorted(escapes,key=lambda v:(v[0],v[1],tuple(v[2].items()))):print(row)
