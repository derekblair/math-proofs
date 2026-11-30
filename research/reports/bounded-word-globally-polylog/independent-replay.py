"""Literal binary mask NFA and exact integer weighted allocation."""
from collections import Counter
from functools import cache
from heapq import heapify,heappop,heappush
from itertools import product

def machine(a,b):
    A=(1<<a)-1; R=(1<<(b-1))-1; S=(1<<b)-1; root=('start',)
    @cache
    def choices(m,full):
        free=full^m;s=free;out=[]
        while True:
            out.append(m|s)
            if not s:return tuple(out)
            s=(s-1)&free
    def waiting_start(m):
        return tuple(('W',1,z) for z in choices(m,R))+tuple(('M',1,z) for z in choices(0,S))
    @cache
    def edge(x,c):
        if x==root:return (('A',1,0),)+waiting_start(0) if c==0 else ()
        phase,inside,m=x
        if phase=='W' and not inside:return waiting_start(m) if c==0 else ()
        if not inside:return ((phase,1,m),) if c==0 else ()
        if phase=='M':
            if c==0:return tuple(('M',1,z) for z in choices(m,S))
            return (('D',0,0),) if m==S else ()
        if c==0:return (x,)
        if phase=='A':return tuple(('A',0,z) for z in choices(m,A))
        return ((phase,0,m),)
    def count(w):
        D={root:1}
        for c in w:
            N=Counter()
            for x,m in D.items():
                edges=edge(x,c);assert len(edges)==len(set(edges))
                for y in edges:N[y]+=m
            D=N
        return D.get(('D',0,0),0)+D.get(('A',0,A),0)
    return count

def expected(a,b,w):
    run=0;L=[]
    for c in w:
        if not c:run+=1
        else:
            if not run:return 0
            L.append(run);run=0
    if run or not L:return 0
    return len(L)**a+sum(i**(b-1)*s**b for i,s in enumerate(L,1))

def exact_fixed_K(n,K,b):
    T=n-2*K
    H=[(i**(b-1)*(2**b-1),i,1) for i in range(1,K+1)];heapify(H)
    score=sum(i**(b-1) for i in range(1,K+1))
    for _ in range(T):
        delta,i,s=heappop(H);score+=delta;s+=1
        heappush(H,(i**(b-1)*((s+1)**b-s**b),i,s))
    return score

def exact_opt(n,a,b):
    z=(n-1)**b+1;kopt=1
    for k in range(1,n//2+1):
        if k**a>=z:break
        t=k**a+exact_fixed_K(n,k,b)
        if t<z:z,kopt=t,k
    return z,kopt

if __name__=='__main__':
    num=0
    for a,b in ((3,2),(4,2),(4,3),(6,4)):
        F=machine(a,b)
        for n in range(13):
            pos=[]
            for w in product(range(2),repeat=n):
                f=F(w);assert f==expected(a,b,w);num+=1
                if f:pos.append(f)
            assert (min(pos) if pos else None)==(exact_opt(n,a,b)[0] if n>=2 else None)
        print((a,b),'exact (count, K) at n=100/300/1200:',[exact_opt(n,a,b) for n in (100,300,1200)])
    print(num,'literal binary count checks, plus exact integer minima')
