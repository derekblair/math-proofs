from itertools import product
from random import Random

def literal(A,E,W,p):
    n,k=len(A),len(W)
    out=0; deriv=[[0]*n for _ in W]
    for f in product(range(n),repeat=k):
        if not all(A[f[u]][f[v]] for u,v in E): continue
        vals=[w[x] for w,x in zip(W,f)]
        def mul(xs):
            a=1
            for x in xs:a=a*x%p
            return a
        out+=mul(vals)
        for u,x in enumerate(f):deriv[u][x]+=mul(vals[:u]+vals[u+1:])
    return out%p,[[x%p for x in row] for row in deriv]

def fast(A,blocks,W,p):
    # Attach blocks in preorder; blocks include their articulation at position 0.
    # Scalar circuit tracks only weights; host edges are constants.
    n=len(A)
    vals=[]; ops=[]
    def node(x,a=-1,b=-1,t=0):
        vals.append(x%p);ops.append((a,b,t));return len(vals)-1
    def add(a,b):return node(vals[a]+vals[b],a,b,1)
    def mul(a,b):return node(vals[a]*vals[b],a,b,2)
    inp=[[node(x) for x in w] for w in W]; msg=[w[:] for w in inp]
    def matrix(X,Y):
        Z=[[node(0) for _ in range(n)] for _ in range(n)]
        for i,j,k in product(range(n),repeat=3):
            Z[i][j]=add(Z[i][j],mul(X[i][k],Y[k][j]))
        return Z
    C=[[node(x) for x in row] for row in A]
    for b in reversed(blocks):
        u,*tail=b
        if len(tail)==1:
            v=tail[0]
            d=[node(0) for _ in range(n)]
            for i,j in product(range(n),repeat=2):
                if A[i][j]:d[i]=add(d[i],msg[v][j])
        else:
            K=C
            for v in tail:
                K=matrix([[mul(z,msg[v][j]) for j,z in enumerate(row)] for row in K],C)
            d=[K[i][i] for i in range(n)]
        msg[u]=[mul(a,b) for a,b in zip(msg[u],d)]
    out=node(0)
    for x in msg[0]:out=add(out,x)
    grad=[0]*len(vals);grad[out]=1
    for i in range(len(vals)-1,-1,-1):
        a,b,t=ops[i]
        if t: 
            grad[a]=(grad[a]+grad[i]*(vals[b] if t==2 else 1))%p
            grad[b]=(grad[b]+grad[i]*(vals[a] if t==2 else 1))%p
    return vals[out],[[grad[x] for x in row] for row in inp]

rng=Random(417); tests=0
for B in [[],[[0,1]],[[0,1,2]],[[0,1,2,3]],[[0,1,2],[0,3,4],[2,5]],
          [[0,1,2],[1,3,4],[4,5,6]],[[0,1],[0,2],[1,3],[1,4],[4,5]],
          [[0,1,2,3],[2,4,5],[3,6]]]:
    k=1+max([0]+[i for b in B for i in b])
    E=[]
    for b in B:E+=list(zip(b,b[1:]+b[:1])) if len(b)>2 else [tuple(b)]
    for _ in range(16):
        n=rng.randrange(1,6); p=rng.choice([2,3,5,7,101])
        A=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i):A[i][j]=A[j][i]=rng.randrange(2)
        W=[[rng.randrange(-2,3) for _ in range(n)] for _ in range(k)]
        assert fast(A,B,W,p)==literal(A,E,W,p), (B,A,W,p)
        tests+=1
print('PASS',tests,'signed weighted cactus totals and all per-role conditioned vectors')
