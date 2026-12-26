#!/usr/bin/env python3
"""Symbolic finite controls only: no requests, transport or service execution."""
from functools import lru_cache
from itertools import combinations, product

def subset(n):
    return [tuple(i for i in range(n) if b>>i & 1) for b in range(1,1<<n)]

def matrices(n):
    V=(1<<(n*n))-1
    rectangles={sum(1<<(i*n+j) for i in A for j in B)
                for A in subset(n) for B in subset(n)}
    checks=0
    ranges=[]
    for P in range(V+1):
        valid=[R for R in rectangles if R&P==R]
        @lru_cache(None)
        def mincover(need):
            if not need:return 0
            first=need&-need
            return 1+min(mincover(need&~R) for R in valid if R&first)
        k=mincover(P)
        # Independent shortest-path enumeration of reachable unions.
        layer={0}
        for depth in range(k):
            assert P not in layer
            layer={u|R for u in layer for R in valid}
        assert P in layer
        for R in rectangles:
            assert (R&P==R)==all(P>>cell&1 for cell in range(n*n) if R>>cell&1)
            checks+=1
        ranges.append(k)
    return checks, max(ranges)

def parity_products():
    checks=0
    for d in range(2,9):
        V=list(product((0,1),repeat=d))
        allowed={x for x in V if sum(x)%2==0}
        safe=set()
        for S in product(((0,),(1,),(0,1)),repeat=d):
            R=set(product(*S))
            if R<=allowed:
                assert len(R)==1
                safe.update(R)
            checks+=1
        assert safe==allowed
    return checks

def graph_close(seeds, routes):
    state=set(seeds)
    while True:
        nxt=state|{child for deps,child in routes if deps<=state}
        if nxt==state:return state
        state=nxt

def paired_observations():
    # All objects are mathematical bits. A public projection, an unauthorized
    # live bit, and a never-released retired bit. The two indicated Bad axes
    # represent different symbolic observable-source selections, not behavior.
    evals=0
    for d in product((0,1),repeat=3):
        for e in product((0,1),repeat=3):
            if d[0]!=e[0]:continue
            for live_selector, retired_recoverable in product((False,True),repeat=2):
                sources=[0]+([1] if live_selector else [])+([2] if retired_recoverable else [])
                delta_sources={i for i in range(3) if d[i]!=e[i]}
                out0=tuple(d[i] for i in sources)
                out1=tuple(e[i] for i in sources)
                assert (out0!=out1)==bool(set(sources)&delta_sources)
                if not live_selector and not retired_recoverable: assert out0==out1
                evals+=1
    # Generic dependency closures: neither singleton raw view suffices, but
    # their union can, so an archive assumption must quantify over unions.
    routes=[({'a','b'},'derived'),({'derived'},'opening')]
    assert 'opening' not in graph_close({'a'},routes)
    assert 'opening' not in graph_close({'b'},routes)
    assert 'opening' in graph_close({'a','b'},routes)
    # Persistent wrapping-ancestor versus no admitted ancestral root.
    routes=[({'ancestor','public-edge'},'opening')]
    assert 'opening' in graph_close({'ancestor','public-edge'},routes)
    assert 'opening' not in graph_close({'public-edge'},routes)
    return evals

if __name__=='__main__':
    print('rectangle safety checks and max 3x3 cover',*matrices(3))
    print('parity product checks',parity_products())
    print('paired symbolic observer selections',paired_observations())
    print('passed')
