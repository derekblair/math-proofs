from itertools import product
from random import Random
R=Random(155630)
gaps={}
def test(T,codes,twists):
    X=[set()for _ in range(4*T)]
    def edge(x,y):X[x].add(y);X[y].add(x)
    for k,t in enumerate(codes):
        for i in range(4):edge(4*k+i,4*k+(i+1)%4)
        # Left ports 0 and t; right ports the other two.
        right=[x for x in range(4) if x not in (0,t)]
        nk=(k+1)%T
        nxt=(0,codes[nk]) if twists[k]==0 else (codes[nk],0)
        for x,y in zip(right,nxt):edge(4*k+x,4*nk+y)
    assert all(len(x)==3 for x in X)
    es={(min(x,y),max(x,y)) for x in range(len(X)) for y in X[x]}
    for s,t in sorted(es):
        if s//4!=t//4 and s//4 not in (0,T-1):continue
        if s//4==t//4 and s//4!=0:continue
        L=[set(),set()]
        def f(x,seen,d,p):
            for y in X[x]:
                if seen>>y&1:continue
                if d==0 and y==t:continue
                q=p^int({x//4,y//4}=={0,T-1})
                if y==t:
                    q^=int({s//4,t//4}=={0,T-1})
                    L[q].add(d+1)
                else:f(y,seen|(1<<y),d+1,q)
        f(s,1<<s,0,0)
        A=sorted(L[0]|L[1]); top=[x for x in A if 2*x>=max(A)]
        assert all(y-x<=32 for x,y in zip(top,top[1:]))
        if len(L[1])>=2:
            B=sorted(L[1]);assert all(y-x<=12 for x,y in zip(B,B[1:]))
        for x,y in zip(top,top[1:]):gaps[y-x]=gaps.get(y-x,0)+1
for i in range(60):
    T=5+(i%3)
    test(T,[R.randrange(1,4)for _ in range(T)],[R.randrange(2)for _ in range(T)])
print('60 literal strict rings; marked upper-half gap spectrum histogram:',sorted(gaps.items()))
