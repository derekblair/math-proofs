from itertools import combinations, permutations
from fractions import Fraction
for n in range(1,7):
    E=list(combinations(range(n),2))
    eid={e:i for i,e in enumerate(E)}
    def em(x,y):return 1<<eid[tuple(sorted((x,y)))]
    cycles={sum(em(c[i], c[(i+1)%5]) for i in range(5))
            for S in combinations(range(n),5)
            for c in ((S[0],)+q for q in permutations(S[1:]))}
    internal=[sum(1<<i for i,(x,y) in enumerate(E) if (S>>x&1) and (S>>y&1))
              for S in range(1<<n)]
    safe=0; record=Fraction(); attainable=set()
    for z in range(1<<len(E)):
        if any(z&m==m for m in cycles):continue
        safe+=1
        adj=[0]*n
        for i,(x,y) in enumerate(E):
            if z>>i&1:adj[x]|=1<<y;adj[y]|=1<<x
        def alpha(S):
            return max(U.bit_count() for U in range(1<<n) if U&S==U and not z&internal[U])
        a=alpha((1<<n)-1);m=z.bit_count()
        assert m<=6*a*a and 5*m<=27*a*a+15*a
        record=max(record,Fraction(m,a*a))
        for v in range(n):
            A=adj[v]
            B=1<<v
            for x in range(n):
                if A>>x&1:B|=adj[x]
            B&=~A
            assert B.bit_count()<=min(3*a-2,4*a-A.bit_count())
    print(n,safe,str(record))
