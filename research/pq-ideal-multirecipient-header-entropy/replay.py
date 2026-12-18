"""Exact integral log-prime signatures for finite classical distributions."""
from collections import Counter
from itertools import product
from random import Random

def factor(n):
    out={};d=2
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1;n//=d
        d+=1
    if n>1:out[n]=out.get(n,0)+1
    return out

def lin(*terms):
    out=Counter()
    for k,D in terms:
        for p,d in D.items():out[p]+=k*d
    return {p:i for p,i in out.items() if i}

def h(rows,*cols):
    C=Counter(tuple(row[i] for i in cols) for row in rows)
    z=Counter({p:d*len(rows) for p,d in factor(len(rows)).items()})
    for n in C.values():
        for p,k in factor(n).items():z[p]-=k*n
    return {p:i for p,i in z.items() if i}

def ch(rows,A,B):
    return lin((1,h(rows,*A,*B)),(-1,h(rows,*B)))

def tc(rows,K,B):
    return lin(*[(1,ch(rows,(k,),B)) for k in K],(-1,ch(rows,K,B)))

def mi(rows,A,B,C):
    return lin((1,ch(rows,A,C)),(-1,ch(rows,A,B+C)))

def check(rows,r):
    S,W,E=(r,),(r+1,),(r+2,);K=tuple(range(r))
    de=[ch(rows,S,(i,)+W+E) for i in K]
    rhs=lin((r-1,ch(rows,S,W+E)),(1,ch(rows,S,K+E)),(-1,tc(rows,K,E)),
            *[(-1,x) for x in de])
    gap=lin((1,ch(rows,W,E)),(-1,rhs))
    residual=lin((1,tc(rows,K,S+W+E)),(1,ch(rows,W,S+K+E)),
                 *[(1,mi(rows,(i,),W,E)) for i in K])
    assert gap==residual
    return rhs,gap,de

def optimum(r,l,a,fresh):
    V=range(1<<(l-a));C=range(1<<a);rows=[]
    for c in C:
        for q in product(V,repeat=r):
            pad=tuple((c,x) for x in q)
            if fresh:
                for sc in C:
                    for t in V:
                        W=(sc^c,)+tuple(t^x for x in q)
                        s=sc,t
                        assert all((c^W[0],x^W[i+1])==s for i,x in enumerate(q))
                        rows.append(pad+(s,W,0))
            else:
                s=c,q[0];W=tuple(q[0]^x for x in q[1:])
                assert all((c,x^W[i-1])==s for i,x in enumerate(q) if i)
                rows.append(pad+(s,W,0))
    rhs,gap,de=check(rows,r)
    assert not gap and not any(de)
    assert not mi(rows,(r,),(r+1,),(r+2,))
    expected=(r*l-(r-1)*a) if fresh else ((r-1)*(l-a))
    val={} if not expected else {2:len(rows)*expected}
    assert rhs==val and h(rows,r+1)==val

def tests():
    for r in range(1,5):
        for a in range(3):
            for fresh in (False,True):optimum(r,2,a,fresh)
    rng=Random(554289)
    for j in range(150):
        r=rng.randrange(1,6)
        rows=[tuple(rng.randrange(k) for k in ([3]*r+[2,4,3]))
              for _ in range(rng.randrange(5,130))]
        check(rows,r)
    print('PASS 24 tight abstract cases and 150 exact classical entropy identities')
if __name__=='__main__':tests()
