#!/usr/bin/env python3
"""Exact finite-field quadrature for posets with a supplied Hasse feedback set."""
from functools import lru_cache
from itertools import permutations,product
from math import factorial,isqrt,prod
from random import Random


def prime_above(x):
    return next(p for p in range(max(2,x+1),2*x+3)
                if all(p%d for d in range(2,isqrt(p)+1)))


def closure(rows):
    r=rows[:]
    for v in range(len(r)):
        for u in range(v):
            if r[v]>>u&1:
                r[v]|=r[u]
    return r


def hasse(rows):
    return [sum(1<<u for u in range(v) if rows[v]>>u&1 and
                not any(rows[v]>>w&1 and rows[w]>>u&1 for w in range(u+1,v)))
            for v in range(len(rows))]


def count(rows):
    @lru_cache(None)
    def visit(mask):
        if mask==(1<<len(rows))-1:
            return 1
        return sum(visit(mask|(1<<v)) for v,r in enumerate(rows)
                   if not mask>>v&1 and not r&~mask)
    return visit(0)


def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return c


def val(a,x,p):
    r=0
    for c in reversed(a):
        r=(r*x+c)%p
    return r


def primitive(a,p):
    return [0]+[(x*pow(i+1,-1,p))%p for i,x in enumerate(a)]


def graph_forest_tables(rows,order):
    H=hasse(rows)
    A=set(order)
    vs=[i for i in range(len(rows)) if i not in A]
    pos={v:i+1 for i,v in enumerate(order)}
    # Endpoints of windows are determined by the SYMBOLIC order, not
    # by the ordering (or coincidence) of the later finite-field values.
    bounds={v:(
        max((pos[a] for a in A if H[v]>>a&1),default=0),
        min((pos[a] for a in A if H[a]>>v&1),default=len(A)+1))
        for v in vs}
    adjacency={v:[w for w in vs if H[v]>>w&1 or H[w]>>v&1] for v in vs}
    seen=set()
    def build(v,par):
        assert v not in seen,"the supplied modulator must leave a forest"
        seen.add(v)
        return (v, [build(w,v) for w in adjacency[v] if w!=par],
                par is None or bool(H[par]>>v&1))
    trees=[]
    for v in vs:
        if v not in seen:
            trees.append(build(v,None))
    return trees,bounds


def conditional(trees,bounds,xs,p):
    xs=(0,)+tuple(xs)+(1,)
    cuts=len(xs)-1
    def visit(node):
        v,children,below=node
        a,b=bounds[v]
        f=[[int(a<=i<b)] for i in range(cuts)]
        for child in children:
            msgs,_=visit(child)
            f=[mul(row,msg,p) for row,msg in zip(f,msgs)]
        fs=[primitive(row,p) for row in f]
        # Polynomial of the parent's position on each interval, obtained
        # by integrating this component up to that variable position.
        running=0
        msg=[]
        for i,pol in enumerate(fs):
            a=val(pol,xs[i],p)
            b=val(pol,xs[i+1],p)
            q=list(pol)
            q[0]=(q[0]+running-a)%p
            running=(running+b-a)%p
            msg.append(q)
        if not below:
            msg=[[((running if j==0 else 0)-c)%p for j,c in enumerate(q)] for q in msg]
        return msg,running
    return prod(visit(t)[1] for t in trees)%p


def quadrature_weights(n,p):
    out=[]
    for x in range(n):
        b=[1]
        den=1
        for y in range(n):
            if y!=x:
                b=mul(b,[-y,1],p)
                den=den*(x-y)%p
        out.append(val(primitive(b,p),1,p)*pow(den,-1,p)%p)
    return out


def residue(rows, anchors, p):
    n=len(rows)
    Q=quadrature_weights(n,p)
    out=0
    for order in permutations(anchors):
        where={a:i for i,a in enumerate(order)}
        if any(rows[b]>>a&1 and where[a]>where[b] for a in anchors for b in anchors):
            continue
        tree,bound=graph_forest_tables(rows,order)
        for u in product(range(n),repeat=len(anchors)):
            xs=[1]*len(u)
            for i in range(len(u)-1,-1,-1):
                xs[i]=u[i]*(xs[i+1] if i+1<len(u) else 1)%p
            jac=prod(pow(x,i,p) for i,x in enumerate(u))%p
            out=(out+prod(Q[x] for x in u)*jac*conditional(tree,bound,xs,p))%p
    return out*factorial(n)%p


def run():
    rng=Random(77856)
    checks=multiple=0
    for n in range(2,9):
        for trial in range(8):
            k=trial%4
            if k>=n:
                continue
            A=tuple(sorted(rng.sample(range(n),k)))
            W=[x for x in range(n) if x not in A]
            rows=[0]*n
            for i,v in enumerate(W):
                if i and rng.randrange(3):
                    rows[v]|=1<<rng.choice(W[:i])
            for u in range(n):
                for v in range(u+1,n):
                    if (u in A or v in A) and rng.randrange(5)==0:
                        rows[v]|=1<<u
            P=closure(rows)
            expected=count(P)
            p=prime_above(n)
            for _ in range(2):
                actual=residue(P,A,p)
                assert actual==expected%p,(P,A,p,expected,actual)
                checks+=1
                multiple+=len(A)>1
                p=prime_above(p)
    print(f"{checks} exact modular forest quadratures; {multiple} with multiple anchors")


if __name__=="__main__":
    run()
