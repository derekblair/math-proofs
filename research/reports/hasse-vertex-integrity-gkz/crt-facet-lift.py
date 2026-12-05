#!/usr/bin/env python3
"""One exact bit-small integer specialization from an auxiliary modular certificate."""
from importlib import import_module as I
from functools import lru_cache
from math import prod
ft=I("facet-transport")
raw=I("one-point-transport")
sat=I("saturation")
st=I("stable-fast-fibre")


def horner(F,t):
    a=0
    for u in reversed(F):a=a*t+u
    return a


class Lift:
    def __init__(self,A,W,p,q,V,D):
        if p==q:raise ValueError("use an auxiliary prime different from p")
        self.model=M=raw.Compact(sat.Saturate(A))
        self.p=p
        inv=pow(p,-1,q)
        self.weights=X=tuple((w%p)+p*((v-w%p)*inv%q)
                            for w,v in zip(W,V))
        self.cert=ft.Certificate(M,X,q,D,keep_integer_weights=True)
        self.cert.step=lru_cache(512)(self.cert.step)
        assert len(X)==len(A)==len(W)==len(V)
        assert all(x%p==w%p and x%q==v%q for x,w,v in zip(X,W,V))

    def exact(self,target):
        o=st.compressed_path(self.model,target)
        if o is None:return raw.g.Fraction(0)
        path,y=o
        if not path:return raw.g.Fraction(1)
        b=(0,)*len(y)
        terms=[]
        for j,l in path:
            N,D=self.cert.step(b,j)
            for t in range(1,l+1):
                den=horner(D,t)
                assert den, (j,l,t)
                terms.append((tuple(tuple(horner(M,t) for M in row) for row in N),den))
            b=tuple(u+l*v for u,v in zip(b,self.cert.A[j]))
        assert b==y
        while len(terms)>1:
            terms=[raw.fast.times(terms[i+1],terms[i]) if i+1<len(terms) else terms[i]
                   for i in range(0,len(terms),2)]
        A,den=terms[0]
        return raw.g.Fraction(A[0][0],den)


if __name__=="__main__":
    tests=0
    lc=I("lucas-cayley")
    cfg=[
        (((((0,),1),((1,),2),((2,),1)),), (1,1,1)),
        (((((0,),1),((1,),1)),(((0,),1),((1,),1))), (1,1,1,2)),
        (((((0,0),1),((1,0),2),((0,1),1)),(((0,0),2),((1,0),4),((0,1),2))),
            (1,1,1,2,3,5)),
    ]
    for F,V in cfg:
        k=len(F)
        A=tuple(a+tuple(int(i==j) for i in range(k))+(1,)
                     for j,G in enumerate(F) for a,w in G)
        W=tuple(w for G in F for a,w in G)
        d=len(A[0])-k-1
        for p,q in ((5,7),(7,11)):
            # The first two arrays are singular at the requested weights;
            # the auxiliary certificate is used solely for constructing exact matrices.
            L=Lift(A,W,p,q,V,2)
            from itertools import product
            for m in ((p-1,)*k, tuple((i+1)%p for i in range(k))):
                want=lc.literal(F,m,p)
                for b in product(range(5),repeat=d):
                    y=raw.rat.mm(L.exact(b+m+(sum(m),)),p)
                    assert y*prod(ft.ff.accelerated([[ (0,1) ]],1,n,p)[0][0] for n in m)%p==want.get(b,0)
                    tests+=1
    assert tests==140,tests
    print(tests,"lifted grouped digit comparisons against literal multiply; exact integer poles absent")
