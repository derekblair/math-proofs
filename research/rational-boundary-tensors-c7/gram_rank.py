from math import isqrt

def primes(start=2):
    p=start
    while True:
        if all(p%d for d in range(2,isqrt(p)+1)):yield p
        p+=1

def rankrows(A,p):
    basis={}
    keep=[]
    for i,row in enumerate(A):
        out=[x%p for x in row]
        for j,b in sorted(basis.items()):
            u=out[j]
            if u:out=[(x-u*y)%p for x,y in zip(out,b)]
        try:j=next(k for k,x in enumerate(out) if x)
        except StopIteration:continue
        v=pow(out[j],-1,p);basis[j]=[(v*x)%p for x in out];keep.append(i)
    return keep

def gram(U):
    return [[len(u&v) for v in U] for u in U]

def limit(d,n):
    # Strictly more bits than maximum absolute determinant of any minor.
    return max(1,d*(max(1,n).bit_length()+d.bit_length())+1)

def rank_independent(A,n):
    p=primes()
    best=[]
    for _ in range(limit(len(A),n)+1):
        B=rankrows(A,next(p))
        if len(B)>len(best):best=B
        if len(best)==len(A):break
    return best

def basis(rows,n):
    def r(lo,hi):
        if hi-lo<=1:return [rows[lo]] if lo<hi and rows[lo] else []
        mid=(lo+hi)//2
        U=r(lo,mid)+r(mid,hi)
        if not U:return []
        return [U[j] for j in rank_independent(gram(U),n)]
    return r(0,len(rows))

def det_inverse_mod(A,p):
    n=len(A)
    W=[[x%p for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    D=1
    for i in range(n):
        j=next((k for k in range(i,n) if W[k][i]),None)
        if j is None:return None
        if i!=j:W[i],W[j]=W[j],W[i];D=-D
        z=W[i][i]; D=D*z%p
        inv=pow(z,-1,p)
        W[i]=[x*inv%p for x in W[i]]
        for j in range(n):
            if i!=j:
                b=W[j][i]
                W[j]=[(x-b*y)%p for x,y in zip(W[j],W[i])]
    return D,[[D*x%p for x in row[n:]] for row in W]

def exact_adj(A,n):
    d=len(A)
    if not d:return 1,[]
    b=limit(d,n)
    M,D,J=1,0,[[0]*d for _ in range(d)]
    for p in primes():
        v=det_inverse_mod(A,p)
        if v is None:continue
        u,U=v;k=pow(M,-1,p)
        D+=M*((u-D)*k%p)
        J=[[x+M*((y-x)*k%p) for x,y in zip(a,t)] for a,t in zip(J,U)]
        M*=p
        if M>1<<(b+1):break
    assert 0<D<=M//2
    J=[[x if x<=M//2 else x-M for x in u] for u in J]
    assert all(sum(A[i][k]*J[k][j] for k in range(d))==D*int(i==j)
        for i in range(d) for j in range(d))
    return D,J

def recover(rows,n):
    U=basis(rows,n)
    D,J=exact_adj(gram(U),n)
    Z=[[len(row&u) for u in U] for row in rows]
    C=[tuple(sum(x*J[i][j] for i,x in enumerate(y)) for j in range(len(U))) for y in Z]
    V=[tuple(int(j in u) for u in U) for j in range(n)]
    assert all(sum(x*y for x,y in zip(a,v))==D*int(j in rows[i])
               for i,a in enumerate(C) for j,v in enumerate(V))
    return D,C,V
