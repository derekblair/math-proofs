#!/usr/bin/env python3
"""Count parse trees of a CNF grammar with prescribed terminal counts."""
from collections import Counter
from functools import lru_cache
from itertools import product
from importlib import import_module
from math import factorial,prod
import random

r=import_module("rational-coefficients")
p=import_module("parikh-automata")


def rational_lift(terminal, binary, s, b, start=0):
    """Explicit proper rational lift. Variables ordered (t,y_0..y_s-1,z_0..)."""
    a=len(b); d=1+s+a; zero=(0,)*d
    unit=tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
    tr=[{} for _ in range(s)]
    for i,sym in terminal:
        alpha=unit[1+s+sym]
        tr[i][alpha]=tr[i].get(alpha,0)+1
    for i,j,k in binary:
        alpha=tuple(x+y for x,y in zip(unit[1+j],unit[1+k]))
        tr[i][alpha]=tr[i].get(alpha,0)+1
    P,D=proper_lift(tr,a,start)
    n=2*sum(b)-1
    return P,D,(n,)+(n,)*s+tuple(b)


def proper_lift(tr,a,start=0):
    """Proper already-normalized polynomial system; per row input monomials."""
    s=len(tr); d=1+s+a; zero=(0,)*d
    unit=tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
    common=(1,)+(1,)*s+(0,)*a
    terms=[[{} for _ in range(s)] for _ in range(s)]
    D={zero:1}
    for i in range(s):
        row={zero:1}
        sz=list(common)
        sz[1+i]=0
        row.update({tuple(u+v for u,v in zip(sz,m)):-c for m,c in tr[i].items()})
        D=p.mul(D,row)
        for j in range(s):
            J={zero:1} if i==j else {}
            for ex,c in tr[i].items():
                if ex[1+j]:
                    e=list(ex); e[1+j]-=1
                    ex2=tuple(u+v for u,v in zip(common,e))
                    J[ex2]=J.get(ex2,0)-c*ex[1+j]
            terms[i][j]=J
    P=p.mul({unit[1+start]:1},p.det(terms,zero))
    return P,D


def solve(terminal,binary,s,b,start=0,*,backend="transport"):
    if not sum(b):
        return 0
    terminal=Counter(terminal)
    classes={}
    for i,quota in enumerate(b):
        if quota:
            profile=tuple(terminal[A,i] for A in range(s))
            if not any(profile):
                return 0
            classes.setdefault(profile,[]).append(quota)
    newb=tuple(sum(q) for q in classes.values())
    newterm=tuple((A,i) for i,profile in enumerate(classes)
                  for A,v in enumerate(profile) for _ in range(v))
    factor=prod(factorial(sum(q))//prod(factorial(j) for j in q) for q in classes.values())
    P,D,target=rational_lift(newterm,binary,s,newb,start)
    out=r.coefficient(P,D,target,backend=backend)
    assert out.denominator==1 and out.numerator>=0
    return factor*out.numerator


def oracle(terminal,binary,s,b,start=0):
    T=Counter(terminal)
    B=[[(j,k) for i,j,k in binary if i==a] for a in range(s)]
    @lru_cache(None)
    def f(i,t):
        n=sum(t)
        if n==0:
            return 0
        if n==1:
            return T[i,t.index(1)]
        return sum(f(j,u)*f(k,tuple(a-b for a,b in zip(t,u)))
                   for j,k in B[i] for u in product(*(range(x+1) for x in t))
                   if 0<sum(u)<n)
    return f(start,tuple(b))


def replay():
    rng=random.Random(232323)
    tests=0
    # Two-variable and mutually recursive grammars. Verify the rational
    # representation itself via exact down-box coefficients, independent
    # of finite-field arithmetic and of the semantic parse recurrence.
    for _ in range(90):
        s=rng.randint(1,2); a=rng.randint(1,2)
        T=tuple((i,j) for i in range(s) for j in range(a) if rng.randrange(2))
        B=tuple((i,j,k) for i,j,k in product(range(s),repeat=3) if rng.randrange(3)==0)
        counts=tuple(rng.randint(0,2) for _ in range(a))
        if not sum(counts):
            continue
        i=rng.randrange(s)
        P,D,target=rational_lift(T,B,s,counts,i)
        assert r.dynamic(P,D,target)==oracle(T,B,s,counts,i),(T,B,counts,i)
        tests+=1
    # S -> SS | a | b gives Catalan(2) * (3 choose 1) = 6 parse trees.
    assert solve(((0,0),(0,1)),((0,0,0),),1,(2,1),backend="literal")==6
    # Mutual recursion and two different terminal profiles.
    assert solve(((0,0),(1,1)),((0,1,0),(1,0,1)),2,(1,1),backend="literal")==1
    # Ambiguous grammar: parse trees need not be distinct words. The
    # fixture also has two terminal symbols in the same profile class.
    assert solve(((0,0),(0,1)),((0,0,0),),1,(1,2),backend="literal")==6
    assert solve(((0,0),),(),1,(1,))==1
    # A signed proper equation with arity zero, one and three:
    # y=x + (x-2z)y + y^3. Compare the sum over admissible marked
    # production counts with an independent total-degree recursion.
    from fractions import Fraction
    tr=({(0,0,1,0):1,(0,1,1,0):1,(0,1,0,1):-2,(0,3,0,0):1},)
    P,D=proper_lift(tr,2)
    d={(0,0):0}
    test2=0
    for m in range(1,5):
        for i in range(m+1):
            j=m-i
            ans=int((i,j)==(1,0))
            if i:ans+=d[i-1,j]
            if j:ans-=2*d[i,j-1]
            for x in range(i+1):
                for y in range(j+1):
                    for z in range(i-x+1):
                        for w in range(j-y+1):
                            ans+=d.get((x,y),0)*d.get((z,w),0)*d.get((i-x-z,j-y-w),0)
            d[i,j]=ans
            found=sum(r.dynamic(P,D,(v,v,i,j)) for v in range(1,2*m))
            assert found==Fraction(ans)
            test2+=1
    print(tests,"random CNF rational-lift checks;",test2,"signed proper-system targets;",
          "3 literal Wilson+CRT cases, 1 actual exact transport")


if __name__=="__main__":
    replay()
