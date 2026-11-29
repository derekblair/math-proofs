from random import Random
from collections import Counter
from itertools import combinations
from rank import finite_count,rational_count
rng=Random(925);S=Counter()
def brute(L):
    return sum((a:=len(x&y))*(a-1)//2 for x,y in combinations(L,2))
def witness(L,m,p):
    allv={(0,i) for i in range(len(L))}|{(1,j) for j in range(m)}
    def induced(S):
        R={j for t,j in S if t==1}
        return [A-R for i,A in enumerate(L) if (0,i) not in S]
    def query(T,S):
        t=sorted(T)
        return sum((-1)**len(I)*finite_count(induced(S|set(I)),m,p,Counter())[0]
                    for k in range(len(t)+1) for I in combinations(t,k))
    T=set()
    while len(T)<4:
        C=sorted(allv-T);r=query(T,set());assert r>0
        while len(C)>1:
            q=len(C)//2;A=set(C[:q])
            if query(T,A)<r:C=C[:q]
            else:C=C[q:]
        T.add(C[0])
    A={i for t,i in T if t==0};B={j for t,j in T if t==1}
    assert len(A)==len(B)==2 and all(B<=L[i] for i in A)
for p,tests in ((2,210),(3,45)):
    for _ in range(tests):
        n=rng.randrange(0,8);m=rng.randrange(0,8)
        L=[{j for j in range(m) if rng.randrange(2)} for i in range(n)]
        C=brute(L);F,d=finite_count(L,m,p,S);Q,r=rational_count(L,m)
        assert F==C==Q
        S['GF'+str(p)+' count fixtures']+=1
        if p==2 and C and S['exact witnesses']<25:witness(L,m,p);S['exact witnesses']+=1
for d in range(1,7):
    n=2**d;L=[{j for j in range(n) if (i&j).bit_count()%2} for i in range(n)]
    F,r=finite_count(L,n,2,S);assert r==d and F==brute(L)
    S['full parity families']+=1
print('PASS',dict(sorted(S.items())))
