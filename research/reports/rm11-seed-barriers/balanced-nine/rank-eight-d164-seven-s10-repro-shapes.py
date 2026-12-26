from collections import Counter
import sys
from itertools import combinations_with_replacement,product
PAL={12,-4,-20,-36}
def H(a):
    a=a[:]
    d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a
def degree(a,r):
    a=a[:]
    for u in range(r):
        for x in range(1<<r):
            if x>>u&1:a[x]^=a[x^(1<<u)]
    return max((j.bit_count() for j,t in enumerate(a) if t),default=0)
s=10
full_only="--full-rows" in sys.argv
for r in ([7] if full_only else [5,6,7]):
    ext=s-(r+1)
    corr=range(8) if r==7 else [6]
    lift=128//(1<<r)
    counts=Counter(); reps=[]
    for rows in combinations_with_replacement(range(1<<ext),r):
        X=tuple(sum(((t>>j)&1)<<i for i,t in enumerate(rows)) for j in range(ext))
        if any(x.bit_count()<2 for x in X) or len(set(X))!=ext:continue
        for signs in product((-1,1),repeat=ext):
            v=[0]*(1<<r)
            for x in [0]+[1<<i for i in range(r)]:v[x]=1
            for x,t in zip(X,signs):v[x]=t
            a=[(((-1)**r*t+1)%3)-1 for t in H(v)]
            w=lift*sum(t!=0 for t in a)
            B=H(a);A=[lift*t for t in B]+[0]*(128-len(B))
            xor=0
            for i,t in enumerate(a*lift):
                if t:xor^=i
            for k in corr:
                if (k-w)%2:continue
                b={0,1}
                bank=[[n for n in range(k+1) if (2*t-6*(k-2*n)) in PAL or -(2*t-6*(k-2*n)) in PAL] for t in A]
                for y,ns in enumerate(bank):
                    b&={ (n+((y&xor).bit_count()%2))%2 for n in ns}
                    if not b:break
                if not b:continue
                peak=max(range(len(A)),key=lambda y:abs(A[y]))
                deg=None
                if r==6 and xor:
                    # Occupied half n odd for six corrections, its complement even.
                    q=[]
                    for y,t in enumerate(A[:len(B)]):
                        fs={sg^((n>>1)&1) for n in bank[y] if n%2 for sg in (0,1)
                            if (-1)**sg*(2*t-6*(k-2*n)) in PAL}
                        assert fs
                        q.append(next(iter(fs)) if len(fs)==1 else -1)
                    deg=degree(q,r) if -1 not in q else 'ambiguous'
                counts[(k,w,abs(A[peak]),bool(xor),deg)]+=1
                reps.append((X,signs,k,w,A[peak],peak,xor,tuple(sorted(b))))
    if r==6:
        checked={(w,d):n for (k,w,_a,u,d),n in counts.items() if u and d not in (0,1)}
        assert not checked
    if full_only:
        rows=set()
        for (x,y),(a,b),k,*_ in reps:
            if x>y:x,y,a,b=y,x,b,a
            rows.add((x,y,a,b,k))
        assert len(rows)==433
        for row in sorted(rows,key=lambda x:(x[-1],x)):print(*row)
    else:
        print(r,counts)
