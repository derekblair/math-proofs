"""Exact undirected simple C4 count from n and deduplicated labeled edges."""
from collections import Counter

def walsh(tags, q):
    y=[0]*q
    for a,v in tags.items(): y[a]=v
    h=1
    while h<q:
        for j in range(0,q,2*h):
            for i in range(j,j+h): y[i],y[i+h]=y[i]+y[i+h],y[i]-y[i+h]
        h*=2
    return y

def parity(x): return x.bit_count()&1

def chart(adj, n, cap):
    """Return actual row/column tags, or stop once 2**rank > cap."""
    p=[]; a=[]; b=[0]*n; F=[n]; q=1
    for row in adj:
        x=0
        for k,j in enumerate(p):
            if parity(x&b[j]) != (j in row):x|=1<<k
        if any(not parity(x&b[j]) for j in row) or n-F[x] != 2*len(row):
            if 2*q>cap: return None
            pivot=None
            for j in range(n):
                if parity(x&b[j]) != (j in row):
                    if pivot is None:pivot=j
                    b[j]|=q
            assert pivot is not None and pivot not in p
            p.append(pivot); x|=q; q*=2
            F=walsh(Counter(b),q)
        a.append(x)
    return a,b,q

def trace(n,E):
    if n<3:return 2*len(E)
    h=n//2; nx=n-h; L=[]; R=[]
    B=[set() for _ in range(h)]
    for i,j in E:
        if j<h:L.append((i,j))
        elif i>=h:R.append((i-h,j-h))
        else:B[i].add(j-h)
    fit=chart(B,nx,n*n)
    if fit is None:
        M=[0]*n
        for i,j in E:M[i]|=1<<j;M[j]|=1<<i
        return sum((a&b).bit_count()**2 for a in M for b in M)
    a,b,q=fit
    A,C=Counter(a),Counter(b)
    def side(T,O,edges):
        d=[Counter() for _ in T]
        for i,j in edges:d[i][T[j]]+=1;d[j][T[i]]+=1
        groups={t:Counter() for t in T}; f=0
        for i,c in enumerate(d):
            groups[T[i]].update(c)
            F=walsh(c,q); D=sum(c.values())
            f+=sum(v*((D-F[y])//2)**2 for y,v in O.items())
        out={}
        for x,c in groups.items():
            F=walsh(c,q); D=sum(c.values())
            for y in O:out[x,y]=(D-F[y])//2
        return f,out
    ab,U=side(a,C,L);ba,V=side(b,A,R)
    mixed=sum(U[x,y]*V[y,x] for x in A for y in C)
    F=walsh(C,q)
    alt=sum(u*v*((nx-F[x]-F[y]+F[x^y])//4)**2 for x,u in A.items() for y,v in A.items())
    return trace(h,L)+trace(nx,R)+4*(ab+ba+mixed)+2*alt

def count(n,edges):
    if n<0:raise ValueError('negative vertex count')
    E=sorted({tuple(sorted((i,j))) for i,j in edges})
    if any(not (0<=i<j<n) for i,j in E):raise ValueError('not a simple graph')
    d=[0]*n
    for i,j in E:d[i]+=1;d[j]+=1
    t=trace(n,E)-2*sum(x*x for x in d)+sum(d)
    assert t>=0 and t%8==0
    return t//8

if __name__=='__main__':
    import json,sys
    src=json.load(sys.stdin)
    print(count(src['n'],src['edges']))
