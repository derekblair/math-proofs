#!/usr/bin/env python3
"""Synthetic Shamir refresh metadata audit; no share values are accepted."""
from itertools import permutations
from random import Random


def linear(rows, n, p):
    """Return one point and a direction basis, or None."""
    a = [list(x % p for x in row) for row in rows]
    assert all(len(z) == n+1 for z in a)
    lead = []
    j = 0
    for c in range(n):
        i = next((i for i in range(j, len(a)) if a[i][c]), None)
        if i is None:
            continue
        a[j], a[i] = a[i], a[j]
        q = pow(a[j][c], -1, p)
        a[j] = [q*x % p for x in a[j]]
        for i, row in enumerate(a):
            if i != j and row[c]:
                q = row[c]
                a[i] = [(u-q*v) % p for u,v in zip(row,a[j])]
        lead.append(c)
        j += 1
    if any(row[n] and not any(row[:n]) for row in a[j:]):
        return None
    point = [0]*n
    for i,c in enumerate(lead):
        point[c] = a[i][n]
    basis = []
    for c in range(n):
        if c not in lead:
            y = [0]*n
            y[c] = 1
            for i,b in enumerate(lead):
                y[b] = -a[i][c] % p
            basis.append(y)
    return point, basis


def value(a, x, p):
    q = 0
    for c in reversed(a):
        q = (q*x+c) % p
    return q


def canonical(space, n, p):
    point, basis = space
    _, orthogonal = linear((v+[0] for v in basis), n, p)
    return [v+[sum(u*w for u,w in zip(v,point)) % p] for v in orthogonal]


def equation(x, n, p):
    return [pow(x,j,p) for j in range(1,n+1)]


def audit(k, p, sites, direct, differences):
    """Return private flag and safe-single-addition masks (booleans) if private.

    The inputs are distinct nonzero public evaluation points and observed-index
    sets. Differences may connect only consecutive epochs in this reference.
    """
    assert 2 <= k <= len(sites) and direct and len(differences)+1 == len(direct)
    assert len(set(sites)) == len(sites) and all(0 < x < p for x in sites)
    h = len(sites)
    d = k-1
    T = len(direct)
    assert all(0 <= j < h for S in direct+differences for j in S)
    # Distinct, nonzero Vandermonde rows: retaining k direct rows suffices
    # (already inconsistent), and retaining k-1 difference rows freezes slopes.
    sets = lambda S, cap: sorted(S)[:cap]
    rows = [equation(x,d,p) for x in sites]
    local = [[rows[j]+[-1] for j in sets(S,k)] for S in direct]
    delta = [[rows[j]+[0] for j in sets(S,d)] for S in differences]
    kernels = [linear(M,d,p)[1] for M in delta]
    F = [linear(local[0],d,p)]
    if F[0] is None:
        return False, None, None
    for ker, A in zip(kernels, local[1:]):
        origin, dirs = F[-1]
        F.append(linear(canonical((origin,dirs+ker),d,p)+A,d,p))
        if F[-1] is None:
            return False, None, None
    B = [linear(local[-1],d,p)]
    for ker,A in zip(reversed(kernels),reversed(local[:-1])):
        origin, dirs = B[-1]
        B.append(linear(canonical((origin,dirs+ker),d,p)+A,d,p))
        assert B[-1] is not None
    B.reverse()
    singles = []
    transitions = []
    for f,b in zip(F,B):
        sol=linear(canonical(f,d,p)+canonical(b,d,p),d,p)
        assert sol is not None
        singles.append(sol)
    for f,b,rows_delta in zip(F,B[1:],delta):
        req = [v[:-1]+[0]*d+v[-1:] for v in canonical(f,d,p)]
        req += [[0]*d+v for v in canonical(b,d,p)]
        req += [[-x for x in v[:-1]]+v for v in rows_delta]
        sol=linear(req,2*d,p)
        assert sol is not None
        diff=lambda x:[(x[d+i]-x[i]) % p for i in range(d)]
        transitions.append((diff(sol[0]),[diff(v)for v in sol[1]]))
    flag = lambda S,c: [value([c]+S[0],x,p)==0 or any(value([0]+v,x,p) for v in S[1]) for x in sites]
    return True,[flag(S,1)for S in singles],[flag(S,0)for S in transitions]



def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a

def pgcd(a,b,p):
    a,b=trim(a),trim(b)
    while b:
        q=pow(b[-1],-1,p)
        while len(a)>=len(b):
            s=a[-1]*q%p
            d=len(a)-len(b)
            for j,v in enumerate(b):a[d+j]=(a[d+j]-s*v)%p
            a=trim(a)
        a,b=b,a
    if not a:return []
    q=pow(a[-1],-1,p)
    return [x*q%p for x in a]

def metadata_summary(space,c,p):
    point, dirs=space
    g=[]
    for a in dirs:g=pgcd(g,[0]+a,p)
    return [c]+point,g

def safe(summary,x,p):
    a,g=summary
    return value(g,x,p)!=0 or value(a,x,p)==0

def audit_forest(k,p,sites,direct,edges):
    """Return per-vertex and per-listed-edge polynomial summaries.

    edges: (u,v, public indices) on a forest, including optional empty links.
    A directed u->v difference means epoch v minus epoch u.
    """
    n=len(direct);d=k-1
    assert n and 2<=k<=len(sites)
    E=[[]for _ in range(n)]
    kernels=[]
    def evals(X,cap,c):
        X=list(set(X))[:cap]
        return [equation(sites[x],d,p)+[c]for x in X]
    L=[linear(evals(S,k,-1),d,p) for S in direct]
    if any(x is None for x in L):return False,None,None
    for i,(u,v,A) in enumerate(edges):
        assert 0<=u<n and 0<=v<n and u!=v
        E[u].append((v,i));E[v].append((u,i))
        kernels.append(linear(evals(A,d,0),d,p)[1])
    parents=[None]*n;order=[]
    for u in range(n):
        if parents[u] is not None:continue
        parents[u]=(-1,-1)
        stack=[u]
        while stack:
            v=stack.pop();order.append(v)
            for w,j in E[v]:
                if parents[v]==(w,j):continue
                assert parents[w] is None,"adjacency must be a forest"
                parents[w]=(v,j);stack.append(w)
    msg={}
    def inf(a,b):
        if a is None or b is None:return None
        return linear(canonical(a,d,p)+canonical(b,d,p),d,p)
    def shift(a,j):
        if a is None:return None
        return a[0],a[1]+kernels[j]
    for u in reversed(order):
        w,j=parents[u]
        a=L[u]
        for v,i in E[u]:
            if v!=w:a=inf(a,shift(msg[v,u],i))
        if a is None:return False,None,None
        if w!=-1:msg[u,w]=a
    full=[None]*n
    for u in order:
        incoming=[shift(msg[v,u],j)for v,j in E[u]]
        prefix=[L[u]]
        for C in incoming:prefix.append(inf(prefix[-1],C))
        full[u]=prefix[-1]
        suffix=([0]*d,[[int(i==j) for j in range(d)]for i in range(d)])
        for i in range(len(incoming)-1,-1,-1):
            v,j=E[u][i]
            if v!=parents[u][0]:msg[u,v]=inf(prefix[i],suffix)
            suffix=inf(suffix,incoming[i])
    summaries=[]
    for u,v,Q in edges:
        delta=evals(Q,d,0)
        req=[r[:-1]+[0]*d+r[-1:]for r in canonical(msg[u,v],d,p)]
        req += [[0]*d+r for r in canonical(msg[v,u],d,p)]
        req += [[-x for x in r[:-1]]+r for r in delta]
        sol=linear(req,2*d,p)
        assert sol is not None
        diff=lambda x:[(x[d+i]-x[i])%p for i in range(d)]
        summaries.append(metadata_summary((diff(sol[0]),[diff(x)for x in sol[1]]),0,p))
    return True,[metadata_summary(x,1,p) for x in full],summaries


def brute_forest(k,p,sites,direct,edges):
    d=k-1
    n=d*len(direct)
    def row(u,v,j):
        z=[0]*(n+1)
        for i,x in enumerate(equation(sites[j],d,p)):
            z[u*d+i]=x if v is None else -x
            if v is not None:z[v*d+i]=x
        if v is None:z[-1]=-1
        return z
    M=[row(u,None,j)for u,A in enumerate(direct)for j in A]
    M += [row(u,v,j)for u,v,A in edges for j in A]
    if linear(M,n,p) is None:return False,None,None
    result=lambda u,v:[linear(M+[row(u,v,j)],n,p) is not None for j in range(len(sites))]
    return True,[result(u,None)for u in range(len(direct))],[result(u,v)for u,v,A in edges]

def batch(k, p, sites, direct, differences):
    """Separate literal global rank solver on the k-1 slopes of every epoch."""
    d = k-1
    n = d*len(direct)
    M=[]
    def row(e,j,single):
        z=[0]*(n+1)
        for i,x in enumerate(equation(sites[j],d,p)):
            z[e*d+i]=x if single else -x
            if not single:z[(e+1)*d+i]=x
        if single:z[-1]=-1
        return z
    for e,S in enumerate(direct):
        M += [row(e,j,True) for j in S]
    for e,S in enumerate(differences):
        M += [row(e,j,False) for j in S]
    if linear(M,n,p) is None:
        return False,None,None
    return True,[[linear(M+[row(e,j,True)],n,p) is not None for j in range(len(sites))]
                 for e in range(len(direct))],[[linear(M+[row(e,j,False)],n,p) is not None
                 for j in range(len(sites))] for e in range(len(differences))]


def main():
    rng=Random(442501)
    tests=checks=0
    for p in [5,7,11,17,31]:
        sites=list(range(1,min(p,7)))
        for k in range(2,min(5,len(sites))+1):
            for t in range(1,8):
                for i in range(18):
                    choices=[set(rng.sample(range(len(sites)),rng.randrange(min(len(sites),k)+1))) for _ in range(2*t-1)]
                    D,Z=choices[:t],choices[t:]
                    a=audit(k,p,sites,D,Z)
                    assert a==batch(k,p,sites,D,Z),(p,k,t,D,Z)
                    tests+=1
                    if a[0]:checks+=(2*t-1)*len(sites)
    print(tests,"synthetic transcript profiles;",checks,"exact contingency checks")
    sites=list(range(1,7))
    D=[{i%6}if i%11==0 else set() for i in range(1024)]
    Z=[{i%6, (i+1)%6} if i%5==0 else set() for i in range(1023)]
    a=audit(4,17,sites,D,Z)
    assert a[0]
    print("1024-epoch privacy and",sum(len(v)for v in a[1]+a[2]),"single-addition decisions")
    a0=[{0,1},{0,2}]
    assert audit(3,7,sites,a0,[{0}])[0]
    assert not audit(3,7,sites,a0,[{3}])[0]
    profiles=checked=0
    for p in (5,7,11,17):
        points=list(range(1,min(7,p)))
        for k in range(2,min(5,len(points))+1):
            for n in range(1,9):
                for i in range(12):
                    draw=lambda:set(rng.sample(range(len(points)),rng.randrange(min(k,len(points))+1)))
                    D=[draw()for _ in range(n)]
                    E=[(rng.randrange(v),v,draw())for v in range(1,n) if rng.randrange(4)]
                    a=audit_forest(k,p,points,D,E)
                    b=brute_forest(k,p,points,D,E)
                    assert a[0]==b[0]
                    if a[0]:
                        assert tuple([[safe(S,x,p)for x in points]for S in ls]for ls in a[1:])==b[1:]
                        checked+=(n+len(E))*len(points)
                    profiles+=1
    star=[(0,v,{0,1} if v%5==0 else set())for v in range(1,1024)]
    z=audit_forest(4,17,sites,[set() for _ in range(1024)],star)
    assert z[0] and all(safe(S,x,17)for K in z[1:]for S in K for x in sites)
    print(profiles,"forest profiles;",checked,"contingency checks; 1024-node star control")


if __name__=="__main__":
    main()
