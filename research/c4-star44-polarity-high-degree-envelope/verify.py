from itertools import combinations
from collections import Counter

def run(q):
    V=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
    N=len(V); U=(1<<N)-1
    B=[sum(1<<j for j,w in enumerate(V) if sum(x*y for x,y in zip(v,w))%q==0) for v in V]
    def each(mask):
        while mask:
            t=mask&-mask; mask^=t
            yield t.bit_length()-1
    A=sum(1<<i for i in range(N) if B[i]>>i&1)
    P=[[B[i]&B[j] for j in range(N)] for i in range(N)]
    assert all(B[i].bit_count()==q+1 for i in range(N))
    assert all(P[i][j].bit_count()==1 for i,j in combinations(range(N),2))
    assert A.bit_count()==q+1
    assert all((B[i]&A).bit_count()==1 if A>>i&1 else (B[i]&A).bit_count() in (0,2) for i in range(N))
    C=[x&A for x in B]
    def close(m):
        old=0
        while m!=old:
            if m==U:return U
            z=m^old;xs=list(each(m));old=m
            for i in each(z):
                m|=C[i]
                for j in xs:
                    if i!=j:m|=P[i][j]
        return m
    known={0}; todo=[0]
    while todo:
        m=todo.pop()
        for i in each(U^m):
            s=close(m|1<<i)
            if s!=U and not s in known:known.add(s);todo.append(s)
    def literal(m):
        return all((B[i]&(U^m)&~(1<<i)).bit_count()>=q for i in each(U^m))
    assert all(literal(m) for m in known)
    def enumerate_naive(k):
        return sum(literal(sum(1<<i for i in Q)) for Q in combinations(range(N),k))
    for k in range(4 if q<=7 else 3):
        assert enumerate_naive(k)==sum(m.bit_count()==k for m in known)
    described={0}|{1<<i for i in range(N) if C[i]==0 or C[i]==1<<i}
    for i in range(N):
        if A>>i&1:continue
        base=(1<<i)|C[i]
        orbits=[]
        for j in each(B[i]&~A):
            if C[j]:continue
            z=P[i][j].bit_length()-1
            assert (B[i]&B[z])==1<<j and z!=j
            if z>j and C[z]==0:orbits.append((1<<j)|(1<<z))
        choices=[base]
        for o in orbits: choices += [o|s for s in choices]
        described.update(choices)
    assert described==known, (q,len(described),len(known))
    c=Counter(m.bit_count() for m in known)
    assert not any(k and k%2==0 for k in c)
    print(q,N,dict(sorted(c.items())),flush=True)
    return c
assert not run(3)[2]
run(5)
assert dict(run(7))=={0:1,1:29,3:42,5:21}
run(11)
