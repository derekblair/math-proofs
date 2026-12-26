"""Exact multiplication-image membership in F2[(Z/2)^m].
Arrays represent polynomials in square-zero variables. Ranked subset
convolution and sparse products independently audit integer XOR multiplication.
"""
from random import Random
from functools import lru_cache

def nnz(f):
    while f:
        b=f & -f
        yield b.bit_length()-1
        f ^= b

def sparse_mul(f,g):
    out=0
    if f.bit_count()>g.bit_count():
        f,g=g,f
    for i in nnz(f):
        for j in nnz(g):
            if not i & j:
                out ^= 1 << (i|j)
    return out

@lru_cache(None)
def masks(n):
    R=[0]*(n+1)
    L=[0]*n
    for i in range(1<<n):
        R[i.bit_count()] |= 1<<i
        for j in range(n):
            if not i>>j&1:
                L[j] |= 1<<i
    return R,L

def ranked_mul(f,g):
    if not f or not g:
        return 0
    n=(max(f.bit_length(),g.bit_length())-1).bit_length()
    ranks,low=masks(n)
    def z(v):
        for i,L in enumerate(low):
            v ^= (v&L) << (1<<i)
        return v
    F=[z(f&r) for r in ranks]
    G=[z(g&r) for r in ranks]
    out=0
    for k,r in enumerate(ranks):
        h=0
        for i in range(k+1):
            h ^= F[i]&G[k-i]
        out |= z(h)&r
    return out

def mul(f,g):
    """Word-RAM route: integral XOR convolution and an exact division."""
    if not f or not g:
        return 0
    n=(max(f.bit_length(),g.bit_length())-1).bit_length()
    N=1<<n
    _,lo=masks(n)
    def convert(u):
        for i,L in enumerate(lo):
            u ^= (u & (L<<(1<<i))) >> (1<<i)
        return u
    def H(A):
        step=1
        while step<N:
            for i in range(0,N,2*step):
                for j in range(i,i+step):
                    x,y=A[j],A[j+step]
                    A[j],A[j+step]=x+y,x-y
            step*=2
        return A
    a,b=convert(f),convert(g)
    t=H([(a>>i)&1 for i in range(N)])
    v=H([(b>>i)&1 for i in range(N)])
    w=H([x*y for x,y in zip(t,v)])
    assert all(x%N==0 for x in w)
    return convert(sum(((x//N)&1)<<i for i,x in enumerate(w)))

def parts(f,i,j,n):
    P=[0]*4
    rest=[k for k in range(n) if k not in (i,j)]
    for s in nnz(f):
        p=(s>>i&1)+2*(s>>j&1)
        z=sum((s>>k&1)<<l for l,k in enumerate(rest))
        P[p] ^= 1<<z
    return P

def build(s,n):
    out=[]
    while pair:=next((p for p in nnz(s) if p.bit_count()==2),0):
        i,j=list(nnz(pair))
        d,b,c,a=parts(s,i,j,n)
        assert a&1 and not (b&1 or c&1) and not (d&1)
        assert mul(a,a)==1
        out.append((i,j,a,b,c,n))
        s=d^mul(mul(b,c),a)
        n-=2
    return out,s,n

def substitutions(r,st):
    i,j,a,b,c,n=st
    d,e,f,g=parts(r,i,j,n)
    ca=mul(c,a); ba=mul(b,a); cb=mul(c,b)
    return (d^mul(e,ca)^mul(f,ba)^mul(g,cb),
            mul(e,a)^mul(g,b), f^mul(g,ca), mul(g,a))

def basis(S):
    E={}
    for s in S:
        while s:
            i=s.bit_length()-1
            if i not in E:
                E[i]=s
                break
            s^=E[i]
    return E

def in_span(s,E):
    while s:
        i=s.bit_length()-1
        if i not in E:
            return False
        s^=E[i]
    return True

def combine(P,i,j,n):
    out=0
    rest=[k for k in range(n) if k not in (i,j)]
    for p,f in enumerate(P):
        put=((p&1)<<i)|((p>>1)<<j)
        for z in nnz(f):
            out ^= 1<<(put | sum((z>>l&1)<<k for l,k in enumerate(rest)))
    return out

def inverse(P,st):
    i,j,a,b,c,n=st
    d,e,f,g=P
    ba=mul(b,a)
    return combine((d^mul(e,c)^mul(f,ba)^mul(g,mul(c,ba)),
                    mul(e,a)^mul(g,b),f^mul(g,c),mul(g,a)),i,j,n)

def solve(s,r,n):
    assert all(i.bit_count()>=2 for i in nnz(s))
    if mul(s,r):
        return None
    forms,leaf,d = build(s,n)
    E={}
    if leaf:
        for i in range(1<<d):
            u,src=mul(leaf,1<<i),1<<i
            while u:
                j=u.bit_length()-1
                if j not in E:
                    E[j]=(u,src)
                    break
                v,t=E[j]
                u,src=u^v,src^t
    def lift(q,dep):
        if not q:
            return 0
        if dep==len(forms):
            src=0
            while q:
                j=q.bit_length()-1
                if j not in E:
                    return None
                v,t=E[j]
                q,src=q^v,src^t
            return src
        _,a,b,c=substitutions(q,forms[dep])
        y=lift(a,dep+1)
        if y is None:
            return None
        z=lift(b,dep+1)
        if z is None:
            return None
        return inverse((c,y,z,0),forms[dep])
    return lift(r,0)

def image(s,r,n):
    return solve(s,r,n) is not None

def group_to_nil(e,n):
    for i in range(n):
        d=1<<i
        for x in range(1<<n):
            if not x&d and e>>(x|d)&1:
                e^=1<<x
    return e

def audit():
    rng=Random(1522)
    cases=0
    for n in range(2,9):
        for _ in range(32):
            N=1<<n
            m=(1<<N)-1
            P=sum(1<<i for i in range(N) if i.bit_count()>=2)
            s=rng.getrandbits(N)&P
            E=basis(sparse_mul(s,1<<i) for i in range(N))
            forms,leaf,d=build(s,n)
            r=len(forms)
            rank_leaf=len(basis(sparse_mul(leaf,1<<i) for i in range(1<<d)))
            pred=(N-(1<<r)*((1<<d)-2*rank_leaf))//2
            assert pred==len(E),(n,r,d,pred,len(E))
            for i in range(11):
                q=rng.getrandbits(N)
                if i%3==0:
                    q=sparse_mul(s,q)
                    x=solve(s,q,n)
                    assert x is not None and sparse_mul(s,x)==q
                else:
                    x=solve(s,q,n)
                    assert (x is not None)==in_span(q,E)
                    if x is not None:
                        assert sparse_mul(s,x)==q
                cases+=1
    for n in range(1,11):
        for _ in range(20):
            f,g=(rng.getrandbits(1<<n) for _ in range(2))
            assert mul(f,g)==ranked_mul(f,g)==sparse_mul(f,g)
    print('exact image comparisons',cases,'rank comparisons',7*32,'multiplication comparisons',200)
if __name__=='__main__':
    audit()
