from itertools import combinations
from random import Random
from functools import lru_cache

def demands(n,edges,lives):
    out=[]
    for L in sorted(set(lives)):
        left=L
        while left:
            h=left&-left
            while True:
                H=h
                for a,b in edges:
                    z=1<<a|1<<b
                    if L&z==z and H&z:h|=z
                if H==h:break
            out.append((L,h));left^=h
    return out
def exact_cover(n,D):
    full=(1<<len(D))-1
    covers=[sum(1<<i for i,(L,C) in enumerate(D) if C&H==C and H&L==H) for H in range(1,1<<n)]
    @lru_cache(None)
    def f(q):
        if not q:return 0
        p=q&-q
        return 1+min(f(q&~v) for v in covers if v&p)
    return f(full)
def exact_colors(D):
    E=[sum(1<<j for j,(M,Q) in enumerate(D) if C&M!=C or Q&L!=Q) for L,C in D]
    @lru_cache(None)
    def I(q):
        if not q:return True
        p=q&-q;j=p.bit_length()-1
        return not (E[j]&q) and I(q^p)
    @lru_cache(None)
    def f(q):
        if not q:return 0
        p=q&-q;r=q^p;s=r;z=len(D)
        while True:
            v=p|s
            if I(v):z=min(z,1+f(q^v))
            if not s:return z
            s=(s-1)&r
    return f((1<<len(D))-1)

checks=0
for n in range(1,4):
    E=list(combinations(range(n),2))
    for ep in range(1<<len(E)):
        e=[x for j,x in enumerate(E) if (ep>>j)&1]
        for l in range(1<<(1<<n)):
            D=demands(n,e,[i for i in range(1<<n) if (l>>i)&1])
            assert exact_cover(n,D)==exact_colors(D)
            checks+=1
R=Random(250)
for n in (4,5):
    E=list(combinations(range(n),2))
    for t in range(120):
        e=[x for x in E if R.randrange(2)]
        D=demands(n,e,R.sample(range(1<<n),4))
        assert exact_cover(n,D)==exact_colors(D)
        checks+=1
windows=0
for n in range(2,10):
    m=(1<<n)-1
    E=[(i,i+1) for i in range(n-1)]
    for w in range(1,n):
        L=[m^(((1<<w)-1)<<i) for i in range(n-w+1)]
        assert exact_cover(n,demands(n,E,L))==n-w+1
        assert exact_cover(n,demands(n,E,L+[m]))==n-w+2
        windows+=2
print(f"cover_vs_coloring={checks} fixed_width_controls={windows}")
