import sys
from collections import Counter
PAL={12,-4,-20,-36}
def chi(x,y):return 1-2*((x&y).bit_count()%2)
def H(a):
    a=a[:]
    d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a
def rank(q):
    for i in range(7):
        for x in range(128):
            if x>>i&1:q[x]^=q[x^(1<<i)]
    if any(t and x.bit_count()>2 for x,t in enumerate(q)):return -1
    b={}
    for i in range(7):
        v=sum(q[(1<<j)^(1<<i)]<<j for j in range(7) if j!=i)
        while v:
            x=v.bit_length()-1
            if x in b:v^=b[x]
            else:b[x]=v;break
    return len(b)
C=Counter()
for row in sys.stdin:
    p=list(map(int,row.split()))
    if p[-1]!=1:continue
    v=[0]*128
    for x in (0,1,2,4,8,16,32,64):v[x]=1
    for x,t in zip(p[:5],p[5:10]):v[x]=t
    a=[(-x+1)%3-1 for x in H(v)]
    w=sum(i!=0 for i in a)
    if w!=71:continue
    C['rows']+=1;x=0
    for i,t in enumerate(a):
        if t:x^=i
    A=H(a)
    for f in (-1,1):
        if a[x] and a[x]!=f:continue
        Z=[2*B-6*f*chi(x,y) for y,B in enumerate(A)]
        if not all(z in PAL or -z in PAL for z in Z):continue
        C['palette']+=1
        q=[int(z not in PAL) for z in Z]
        if rank(q[:])!=6:continue
        C['rank6']+=1
        W=H([1-2*t for t in q])[x]
        if W==16*f or (not W and a[x]):C['pin']+=1
print(C)
