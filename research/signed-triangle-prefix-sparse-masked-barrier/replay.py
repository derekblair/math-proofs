"""Exact signed tripartite reduction and analytic workload replay."""
from fractions import Fraction
from random import Random

def prefixes(events):
    a, values = {}, []
    for u,v,d in events:
        x,y=a.setdefault(u,{}),a.setdefault(v,{})
        small,other=(x,y) if len(x)<=len(y) else (y,x)
        values.append(d*sum(c*other.get(k,0) for k,c in small.items()))
        x[v]=y[u]=x.get(v,0)+d
    return values

def embed(A,B,Q):
    stages=[((0,u),(1,w),x) for (u,w),x in A.items()]
    stages += [((1,w),(2,v),x) for (w,v),x in B.items()]
    stages += [((0,u),(2,v),1) for u,v in Q]
    got=prefixes(stages)
    assert not any(got[:len(A)+len(B)])
    return got[len(A)+len(B):]

def random_reductions():
    rng=Random(73158)
    for _ in range(300):
        rows,mid,cols=[range(rng.randrange(1,13)) for i in range(3)]
        def make(i,j):
            return {(u,v):Fraction(rng.randrange(-9,10),rng.randrange(1,6))
                    for u in i for v in j if rng.random()<.43}
        A,B=make(rows,mid),make(mid,cols)
        Q=list(make(rows,cols)); rng.shuffle(Q)
        want=[sum(A.get((u,w),0)*B.get((w,v),0) for w in mid) for u,v in Q]
        assert embed(A,B,Q)==want

def explicit(n,d):
    assert n>=2*d
    h=d//2
    A={(u,(u+k)%n):Fraction(1 if (u+k)%2 else -1,1+(3*u+k)%7)
       for u in range(n) for k in range(d)}
    B={((v+k)%n,v):Fraction(-1 if (v+k)%2 else 1,1+(v+3*k)%5)
       for v in range(n) for k in range(d)}
    Q=[(u,(u+j)%n) for j in range(h) for u in range(n)]
    assert len(set(Q))==n*h
    coeff=[]; total=0
    for i,(u,v) in enumerate(Q):
        j=i//n
        common={w for w in range(n) if (u,w) in A and (w,v) in B}
        assert len(common)==d-j
        total+=len(common)
        coeff.append(sum(A[u,w]*B[w,v] for w in common))
    assert total==n*(h*d-h*(h-1)//2)
    assert embed(A,B,Q)==coeff
    for start in range(len(Q)-n+1):
        block=Q[start:start+n]
        assert len({u for u,v in block})==n
        assert len({v for u,v in block})>=n-1
    return total

if __name__=='__main__':
    random_reductions()
    assert explicit(51,11)==2295
    assert explicit(256,32)==100352
    print('PASS 300 exact random masked products; two explicit balanced workload replays')
