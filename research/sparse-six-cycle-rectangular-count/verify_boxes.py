from functools import lru_cache
from itertools import combinations
from collections import Counter

DEN = 4096
@lru_cache(maxsize=None)
def mm(shape):
    x,y,z=sorted(shape)
    s=x*y+x*z+y*z
    return z+y if x*(z+y)<=z*y else (s*s+4*x*y*z-1)//(4*x*y*z)

def box(g,L,H,target):
    if 2*DEN-max(L)<=target:return True
    P={(i,1):DEN for i in range(g)}
    for j in range(2,g):
        for i in range(g):
            v=(i+j)%g
            opts=[P[i,j-1]+H[(v-1)%g],P[(i+1)%g,j-1]+H[(i+1)%g]]
            for s in range(1,j):
                t=(i+s)%g
                child=max(P[i,s],P[t,j-s])
                if child<min(opts):
                    opts.append(max(child,mm(tuple(sorted(DEN-L[z] for z in (i,t,v))))))
            P[i,j]=min(opts)
    return any(max(P[i,j-i],P[j,g-(j-i)])<=target
               for i,j in combinations(range(g),2))

def verify(g,target):
    Q=[((0,)*g,(DEN,)*g)];count=Counter()
    while Q:
        Ll,Hh=Q.pop()
        L=list(Ll);H=list(Hh)
        # Only rotational symmetry. Do not use the primary checker's
        # reflection convention, and split high-side first in reverse order.
        H[0]=min(H)
        for i in range(1,g): L[i]=max(L[0],L[i])
        if any(x>y for x,y in zip(L,H)):count['empty']+=1;continue
        count['boxes']+=1
        if box(g,L,H,target): count['covered']+=1;continue
        s=max(range(g),key=lambda j:(H[j]-L[j],j))
        k=(H[s]+L[s])//2
        if not L[s]<k<H[s]:
            raise ValueError((g,target,L,H))
        H1=H.copy();H1[s]=k
        L2=L.copy();L2[s]=k
        Q.append((L,H1));Q.append((L2,H))
    print(g,target,DEN,dict(count))
for g,t in ((4,6144),(6,6578)):verify(g,t)
