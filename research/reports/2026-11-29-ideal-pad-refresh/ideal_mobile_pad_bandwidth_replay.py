from itertools import combinations, product

def rank(M, p):
    A = [list(row) for row in M]
    if not A: return 0
    j = 0
    for i in range(len(A[0])):
        t = next((t for t in range(j,len(A)) if A[t][i] % p), None)
        if t is None: continue
        A[t], A[j] = A[j], A[t]
        w = pow(A[j][i], -1, p)
        A[j] = [(x*w) % p for x in A[j]]
        for t in range(j+1,len(A)):
            w = A[t][i]
            A[t] = [(x-w*y) % p for x,y in zip(A[t],A[j])]
        j += 1
        if j == len(A): break
    return j

p=17
profiles=mad=0
for n in range(1,9):
    for b in range(n):
        m=n-b
        for t in range(b+1,n+1):
            d=t-b
            A=[[pow(a,i,p) for a in range(n+d)] for i in range(m)]
            check=lambda I: rank([[row[i] for i in I] for row in A], p)==m
            for I in combinations(range(n+d),m):
                assert check(I)
                mad += 1
            for C in combinations(range(n),b):
                assert check(tuple(i for i in range(n) if i not in C))
            for T in combinations(range(n),t):
                assert check(tuple(i for i in range(n+d) if i not in T))
            for r in range(t,n+1,2):
                e=(r-t)//2
                assert n-r+d+2*e==m
                profiles+=1

# One tiny complete transcript-ball test, not a real system or a primitive.
n,b,r,e,p=5,1,5,1,7
t=r-2*e; d=t-b; m=n-b
A=[[pow(a,i,p) for a in range(n+d)] for i in range(m)]
ntr=0
# For X=0, enumerate up to p^t candidates after solving in any m columns.
for y in product(range(p), repeat=t):
    rhs=[-sum(A[i][j]*y[j] for j in range(t)) % p for i in range(m)]
    Z=[[A[i][j] for j in range(t,n+d)]+[rhs[i]] for i in range(m)]
    for j in range(m):
        h=next(i for i in range(j,m) if Z[i][j])
        Z[h], Z[j]=Z[j], Z[h]
        w=pow(Z[j][j],-1,p)
        Z[j]=[x*w%p for x in Z[j]]
        for i in range(m):
            if i!=j:
                w=Z[i][j]
                Z[i]=[(x-w*v)%p for x,v in zip(Z[i],Z[j])]
    v=y+tuple(row[-1] for row in Z)
    if ntr==0: seen={}
    for j in range(r):
        for a in range(p):
            z=v[:j]+(a,)+v[j+1:n]
            assert seen.setdefault(z,v[n:])==v[n:]
    ntr+=1
assert ntr==p**t
print(f'{profiles} threshold/error profiles; {mad} Vandermonde minors; {ntr} codewords, {len(seen)} decoder balls inputs checked')
