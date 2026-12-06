from itertools import product, combinations, permutations
from random import Random

R=(0,1,2)
def correction(adj):
    n=len(adj)
    weights=[tuple(map(len,adj)),(1,)*n]
    ans=0; hard=0
    for choices in product(*(tuple([-1]+[j for j in R if j!=i]) for i in R)):
        pairs={tuple(sorted((i,j))) for i,j in enumerate(choices) if j>=0}
        u=[weights[int(j>=0)] for j in choices]
        sign=(-1)**sum(j>=0 for j in choices)
        if len(pairs)==3:
            assert sign==-1
            hard+=1
            continue
        if not pairs:
            total=1
            # Here all three unary vectors are degrees, so use the distinct
            # ordered-triple identity directly.
            d=u[0]; s=sum(d)
            total=s**3-3*s*sum(x*x for x in d)+2*sum(x**3 for x in d)
        elif len(pairs)==1:
            i,j=next(iter(pairs)); k=next(iter(set(R)-{i,j})); s=sum(u[k])
            total=sum(u[i][x]*u[j][y]*(s-u[k][x]-u[k][y])
                      for x in range(n) for y in adj[x])
        elif len(pairs)==2:
            p,q=pairs
            j=next(iter(set(p)&set(q)))
            i,k=sorted(set(R)-{j})
            total=0
            for y,D in enumerate(adj):
                a=sum(u[i][x] for x in D)
                b=sum(u[k][x] for x in D)
                d=sum(u[i][x]*u[k][x] for x in D)
                total+=u[j][y]*(a*b-d)
        ans+=sign*total
    assert hard==2
    return ans

def host_neighbors(E,n):
    return [set(range(n)).difference(e) for e in E]

def literal_cycles(E,n):
    rows=host_neighbors(E,n)
    return sum(all((cols[j] in rows[ids[i]]) == (i!=j) for i in R for j in R)
               for cols in permutations(range(n),3) for ids in permutations(range(len(rows)),3))

def triple_cycles(E,n):
    # Secondary literal control: extract each 3x3 submatrix and require every
    # row and every column degree exactly 2.
    rows=host_neighbors(E,n); t=0
    for cols,ids in product(combinations(range(n),3),combinations(range(len(rows)),3)):
        cut=[rows[i]&set(cols) for i in ids]
        if all(len(r)==2 for r in cut) and all(sum(c in r for r in cut)==2 for c in cols):
            t+=1
    return 6*t

def check(n,E,oracle):
    adj=[set() for _ in range(n)]
    for u,v in E: adj[u].add(v); adj[v].add(u)
    direct=sum(all(e in E for e in combinations(X,2)) for X in combinations(range(n),3))
    num=correction(adj)-oracle(sorted(E),n)
    assert num==12*direct, (n,E,num,direct)

if __name__=='__main__':
    for n in range(1,5):
        pairs=list(combinations(range(n),2))
        for bits in range(1<<len(pairs)):
            E={e for i,e in enumerate(pairs) if bits>>i&1}
            check(n,E,literal_cycles)
    r=Random(11377)
    for i in range(60):
        n=5+i%3
        E={e for e in combinations(range(n),2) if r.randrange(7)<1+i%6}
        check(n,E,triple_cycles)
    print('dense one-query identity: 75 exhaustive graphs through n=4, 60 larger independently counted 3x3 controls')
