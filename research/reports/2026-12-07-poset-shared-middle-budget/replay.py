from collections import Counter
from itertools import combinations, permutations
from math import comb
from random import Random

def closure(n, edges):
    lt = [[False]*n for _ in range(n)]
    for a,b in edges: lt[a][b]=True
    for k in range(n):
        for i in range(n):
            if lt[i][k]:
                for j in range(n): lt[i][j] |= lt[k][j]
    assert not any(lt[i][i] for i in range(n))
    return lt

def extensions(lt):
    n=len(lt)
    pred=[sum((1<<i) for i in range(n) if lt[i][j]) for j in range(n)]
    def gen(p,m):
        if len(p)==n:
            yield tuple(p)
        else:
            for i in range(n):
                if (m>>i)&1==0 and pred[i]&~m==0:
                    p.append(i)
                    yield from gen(p,m|1<<i)
                    p.pop()
    return list(gen([],0))

def affected(lt,x,y):
    n=len(lt)
    A={i for i in range(n) if (i==x or lt[i][x]) and not (i==y or lt[i][y] or lt[y][i])}
    B={i for i in range(n) if (i==y or lt[y][i]) and not (i==x or lt[i][x] or lt[x][i])}
    assert x in A and y in B and not A&B
    return A,B

triples = both = posets = 0
for n in range(3,7):
    edges=list(combinations(range(n),2))
    found=set()
    for code in range(1<<len(edges)):
        lt=closure(n,[e for i,e in enumerate(edges) if code>>i&1])
        key=tuple(map(tuple,lt))
        if key in found: continue
        found.add(key)
        posets+=1
        le=extensions(lt)
        D=max(sum(i!=j and not lt[i][j] and not lt[j][i] for j in range(n)) for i in range(n))
        u=D//2; w=D-u
        F=comb(D+u,u)*comb(D+w,w)
        counts=Counter(t for p in le for t in combinations(p,3))
        for (a,b,c),v in counts.items():
            assert F*v>=len(le)
            q=closure(n,[(i,j) for i,j in edges if lt[i][j]]+[(a,b)])
            A=affected(lt,a,b)[0] if not lt[a][b] else set()
            B=affected(q,b,c)[1] if not q[b][c] else set()
            assert not A&B and len(A|B)<=D
            both+=bool(A and B)
            triples+=1
for d in range(101):
    k=d//2; ell=d-k
    assert all(comb(d+s,s)*comb(d+d-s,d-s)<=comb(d+k,k)*comb(d+ell,ell) for s in range(d+1))
from fractions import Fraction as Q
assert Q(559,250)**2<5 and Q(2764,10000)+Q(1,2700)<Q(67,242)
assert 5+3*Q(9,4)<12 and Q(9,4)**2>5
print(f'{posets} posets; {triples} feasible oriented triples ({both} both conditional steps nontrivial); 5,151 split inequalities; Case C and correction constants passed')
