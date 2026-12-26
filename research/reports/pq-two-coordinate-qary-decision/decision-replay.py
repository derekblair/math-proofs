from fractions import Fraction as F
from itertools import accumulate, combinations_with_replacement
from random import Random

def prefix(v):
    return (F(0), *accumulate(sorted(v, reverse=True)))

def low(A, B, fast):
    q = len(A) - 1
    best = F(0)
    for j in range(1,q):
        N = lambda i: A[i]*B[j] - F(j,q)
        if not fast:
            best = max(best, *(N(i)/(i-j) for i in range(j+1,q+1)))
            continue
        lo, hi = j+1, q
        while lo < hi:
            mid = (lo+hi)//2
            if (mid-j)*(N(mid+1)-N(mid)) > N(mid):
                lo = mid+1
            else:
                hi = mid
        best = max(best, N(lo)/(lo-j))
    return best

def info(A,B):
    q = len(A)-1
    diag = all(A[i]*B[i] <= F(i,q) for i in range(1,q+1))
    L,R = low(A,B,True), low(B,A,True)
    assert (L,R) == (low(A,B,False),low(B,A,False))
    return diag, L, R

def flow_possible(A,B,a):
    from math import lcm
    q=len(A)-1
    aa=[A[i+1]-A[i] for i in range(q)]
    bb=[B[i+1]-B[i] for i in range(q)]
    b=F(1,q)-a
    if a<0 or b<0:
        return False
    masses=[x*y for x in aa for y in bb]
    D=lcm(a.denominator,b.denominator,*(m.denominator for m in masses))
    n=q*q+2*q+2
    s,t=n-2,n-1
    gr=[{} for _ in range(n)]
    def add(u,v,c):
        gr[u][v]=int(c)
        gr[v][u]=0
    for k,m in enumerate(masses):
        add(s,k,m*D)
        add(k,q*q+k//q,D)
        add(k,q*q+q+k%q,D)
    for i in range(q):
        add(q*q+i,t,a*D)
        add(q*q+q+i,t,b*D)
    f=0
    from collections import deque
    while f<D:
        seen={s:None}
        Q=deque([s])
        while Q and t not in seen:
            u=Q.popleft()
            for v,c in gr[u].items():
                if c>0 and v not in seen:
                    seen[v]=u
                    Q.append(v)
        if t not in seen: return False
        path=[]
        v=t
        while v!=s:
            u=seen[v]; path.append((u,v)); v=u
        x=min(gr[u][v] for u,v in path)
        for u,v in path:
            gr[u][v]-=x; gr[v][u]+=x
        f+=x
    return True

def main():
    checked=0
    for q in [2,3,4]:
        for D in range(q,16):
            rows=[prefix(map(lambda x:F(x,D),t))
                  for t in combinations_with_replacement(range(D+1),q) if sum(t)==D]
            for k,A in enumerate(rows):
                for B in rows[k:]:
                    d,l,r=info(A,B)
                    holds=l+r<=F(1,q)
                    if q<=3 and d: assert holds
                    if d and holds: assert flow_possible(A,B,l)
                    if not d or not holds: assert not flow_possible(A,B,l)
                    checked+=1
    rng=Random(30029)
    for _ in range(1000):
        q=rng.randrange(2,35)
        P,Q=([rng.randrange(0,100) for i in range(q)] for j in range(2))
        if not sum(P) or not sum(Q): continue
        info(prefix(F(x,sum(P)) for x in P),prefix(F(x,sum(Q)) for x in Q))
    for q in range(4,101):
        A=[F(0)]+[F(i*(q+1),q*(i+1)) for i in range(1,q+1)]
        B=[F(0)]+[F(i+1,q+1) for i in range(1,q+1)]
        assert all(A[i]*B[i]==F(i,q) for i in range(1,q+1))
        assert A[2]*B[1]-F(1,q)==F(1,3*q)>F(1,q*q)==1-A[-2]
        if q<=12:
            d,l,r=info(A,B)
            assert d and l+r>F(1,q) and not flow_possible(A,B,l)
    print(f'{checked} exhaustive rational flow comparisons; 1000 seeded larger searches; 97 family witnesses')
if __name__=='__main__': main()
