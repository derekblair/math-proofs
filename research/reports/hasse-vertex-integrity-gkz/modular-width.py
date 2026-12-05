#!/usr/bin/env python3
"""Last-occurrence transport for exact linear extensions of modular quotients."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, count, permutations
from importlib import import_module
from math import factorial, isqrt, prod
import json
import random
import sys

mom = import_module("moments")
sat = import_module("saturation")


def children_words(sizes, rel):
    """Independent oracle: prefix DP using uncompressed quotient counts."""
    k = len(sizes)
    pred = [tuple(i for i in range(k) if (i, j) in rel) for j in range(k)]

    @lru_cache(None)
    def count(x):
        if x == sizes:
            return 1
        total = 0
        for j in range(k):
            if x[j] < sizes[j] and all(x[i] == sizes[i] for i in pred[j]):
                y = list(x)
                y[j] += 1
                total += count(tuple(y))
        return total

    return count((0,) * k)


def make_fibres(sizes, rel, p):
    """Yield columns and margins for each topological last-occurrence order."""
    k = len(sizes)
    if min(sizes, default=1) <= 0 or p <= sum(sizes):
        raise ValueError("need positive sizes and p greater than total length")
    for order in permutations(range(k)):
        last = {i: g for g, i in enumerate(order)}
        if any(last[i] >= last[j] for i, j in rel):
            continue
        variables = [(i, g) for g in range(k) for i in range(k)
                     if g <= last[i] and all(last[j] < g for j in range(k)
                                            if (j, i) in rel)]
        A = tuple(tuple(int(r == i or r == k + g) for r in range(2*k))
                  for i, g in variables)
        A += tuple(tuple(int(r == k + g) for r in range(2*k)) for g in range(k))
        yield order, variables, A, tuple(n-1 for n in sizes)+(p-1,)*k


def rational_residue(q, p):
    return q.numerator * pow(q.denominator, -1, p) % p


def residue(sizes, rel, p, backend):
    if not sizes:
        return 1
    total = sum(backend(A,b) for _,_,A,b in make_fibres(sizes, rel, p))
    return (-1)**sum(sizes) * rational_residue(total, p) % p


def literal(A,b):
    # Tiny-only enumerator with explicitly resolved one-per-gap slacks.
    k = len(b)//2
    columns = tuple(tuple(i for i,a in enumerate(col) if a) for col in A[:-k])
    facts = [factorial(j) for j in range(max(b)+1)]

    @lru_cache(None)
    def f(j,left):
        if j==len(columns):
            return Fraction(0) if any(left[:k]) else Fraction(1,prod(facts[v] for v in left[k:]))
        i,g=columns[j]
        z=list(left)
        total=Fraction(0)
        for v in range(min(left[i],left[g])+1):
            z[i],z[g]=left[i]-v,left[g]-v
            total+=f(j+1,tuple(z))/facts[v]
        return total

    return f(0,b)


def transport(A,b):
    k = len(b)//2
    slack = list(b[k:])
    path = []
    for i in range(k):
        j = max(j for j,a in enumerate(A[:-k]) if a[i])
        g = next(g for g in range(k) if A[j][k+g])
        slack[g] -= b[i]
        path.extend([j]*b[i])
    for g,c in enumerate(slack):
        assert c >= 0
        path.extend([len(A)-k+g]*c)
    assert tuple(sum(A[j][i] for j in path) for i in range(len(b))) == b
    return sat.evaluate_degree(A,path,(1,)*len(A),sum(b))


def use_transport(sizes, rel):
    """Exact CRT with the proved FPT backend, not the exponential readout oracle."""
    n = sum(sizes)
    r, m = 0, 1
    for p in count(n+1):
        if any(p%d == 0 for d in range(2,1+isqrt(p))):
            continue
        a = residue(sizes, rel, p, transport)
        r += m * (((a-r)*pow(m,-1,p)) % p)
        m *= p
        if m > factorial(n):
            return r


def count_tree(tree):
    """Evaluate a directed modular expression (empty, singleton or substitution)."""
    if tree == "leaf":
        return 1, 1
    mode=tree["kind"]
    child=[count_tree(x) for x in tree["children"]]
    sizes=tuple(n for n,_ in child)
    leading=prod(c for _,c in child)
    n=sum(sizes)
    if mode=="series":
        return n,leading
    if mode=="parallel":
        return n,leading*(factorial(n)//prod(factorial(s) for s in sizes))
    if mode!="quotient" or not sizes or not all(sizes):
        raise ValueError("expected a poset quotient with nonempty children")
    k=len(sizes)
    edges=tuple(tuple(t) for t in tree["arcs"])
    if any(len(t)!=2 or any(not isinstance(i,int) or not 0<=i<k for i in t)
           for t in edges):
        raise ValueError("bad quotient vertex")
    R=closure(k,edges)
    if any(i==j for i,j in R):
        raise ValueError("quotient must be acyclic")
    return n,leading*use_transport(sizes,R)


def closure(k, arcs):
    R=set(arcs)
    for j in range(k):
        for a in range(k):
            for b in range(k):
                if (a,j) in R and (j,b) in R:
                    R.add((a,b))
    return frozenset(R)


def fibre_multinomials(sizes, variables, order):
    """Exact integer event-fibre sum, without Wilson (test oracle only)."""
    n=len(sizes)
    if not n:
        return 1
    caps=tuple(m-1 for m in sizes)

    def rec(j,left,table):
        if j==len(variables):
            if any(left):
                return 0
            return prod(factorial(sum(v for (i,t),v in zip(variables,table) if t==g))
                        for g in range(n))//prod(factorial(v) for v in table)
        i,_=variables[j]
        total=0
        for v in range(left[i]+1):
            z=list(left)
            z[i]-=v
            total+=rec(j+1,tuple(z),table+[v])
        return total

    assert len(order)==n
    return rec(0,caps,[])


def expanded_labelled_count(modules, relations, quotient):
    vertices=tuple((i,j) for i,m in enumerate(modules) for j in range(m))
    pred=[]
    for a in vertices:
        pred.append(sum(1<<q for q,b in enumerate(vertices)
                        if (b[0],a[0]) in quotient or
                        (a[0]==b[0] and (b[1],a[1]) in relations[a[0]])))
    full=(1<<len(vertices))-1
    @lru_cache(None)
    def f(mask):
        if mask==full:
            return 1
        return sum(f(mask|(1<<i)) for i,p in enumerate(pred)
                   if not (mask>>i&1) and (p&mask)==p)
    return f(0)


def replay():
    rng=random.Random(19339)
    samples=set()
    primes=(3,5,7,11,13,17,19)
    for k in range(1,5):
        edges=tuple(combinations(range(k),2))
        for mask in range(1<<len(edges)):
            r=closure(k,(e for j,e in enumerate(edges) if mask>>j&1))
            samples.add(((1,)*k,r))
            for i in range(k):
                samples.add((tuple(1+(i==j) for j in range(k)),r))
    for _ in range(130):
        k=rng.randint(1,4)
        rel=closure(k,(e for e in combinations(range(k),2) if rng.randrange(2)))
        samples.add((tuple(rng.randint(1,3) for _ in range(k)),rel))
    checks=events=recursion=0
    for sizes,rel in sorted(samples,key=lambda t:(t[0],sorted(t[1]))):
        expected=children_words(sizes,rel)
        ps=[p for p in primes if p>sum(sizes)][:2]
        data=list(make_fibres(sizes,rel,ps[0]))
        events+=len(data)
        assert expected==sum(fibre_multinomials(sizes,V,o) for o,V,_,_ in data)
        for p in ps:
            assert residue(sizes,rel,p,literal)==expected%p
            checks+=1
        internal=[closure(m,(e for e in combinations(range(m),2) if rng.randrange(2)))
                  for m in sizes]
        expected_label=expected*prod(children_words((1,)*m,r) for m,r in zip(sizes,internal))
        assert expected_label==expanded_labelled_count(sizes,internal,rel)
        recursion+=1
    print(len(samples),"weighted quotients;",events,"last-order fibres;",checks,
          "Wilson residues;",recursion,"labelled substitution oracles",flush=True)
    assert use_transport((2,),frozenset())==1
    a=residue((1,1),frozenset({(0,1)}),3,transport)
    assert a==1
    # A zero-residual two-color quotient at p=3 also checks a genuinely
    # shared gap between the two incomparable colors.
    v=residue((1,1),frozenset(),3,transport)
    assert v==2
    assert residue((2,1),frozenset(),5,transport)==3
    t={"kind":"parallel","children":[
       {"kind":"quotient","arcs":[[0,1]],"children":["leaf","leaf"]},
       {"kind":"parallel","children":["leaf","leaf"]}]}
    assert count_tree(t)==(4,12)
    print("4 actual rational transport instances and 1 executable substitution tree")

if __name__=="__main__":
    if len(sys.argv)==1:
        replay()
    elif len(sys.argv)==3 and sys.argv[1]=="--tree":
        with open(sys.argv[2]) as f:
            n,c=count_tree(json.load(f))
        print(json.dumps({"size":n,"linear_extensions":c}))
    else:
        raise SystemExit("usage: modular-width.py [--tree input.json]")
