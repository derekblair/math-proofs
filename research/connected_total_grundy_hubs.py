#!/usr/bin/env python3
"""
Connected Grundy total domination: the two-hub extension
========================================================
Connector lemma contributed by Cleveland; crossed review by Peter.

Given bipartite H with shores A,B, add hubs x on A and y on B. Join x
to all of B, y to all of A, and x to y. Attach leaves p at x and q at y.
The result H' is bipartite and connected; adding the hubs to all bags and
attaching two leaf bags proves tw(H') <= tw(H)+2.

A legal total sequence selects rows with a new open neighbor at each
step. Connectivity in this corollary means connectivity of the final
selected vertex set, not every prefix (Scheffler, section 3.1,
https://arxiv.org/html/2508.18104v5).

Lower bound. Select p, q, then an optimum sequence of H, then x, y.
The initial leaves only footprint x and y, so original witnesses remain
available. The final hubs can witness their leaves: no prior selected
vertex is adjacent to a hub's leaf before that hub is selected. The hubs
connect one another and every selected original row and leaf. Thus a
final-connected sequence of length Gamma_t(H)+4 exists.

Upper bound. Give each selected row one new witness. Retain the original
rows supplied with original witnesses; in their original order they
remain legal in H. Each other original row can only use x or y. The
selected leaves too can only use those witnesses, which are distinct
across rows. There are thus at most two extra original or leaf rows
combined, and at most two hub rows. This bounds even the unconnected
optimum by Gamma_t(H)+4.

Consequently Gamma_t^conn(H')=Gamma_t(H')=Gamma_t(H)+4, extending the
conditional lower bound of paired_arc_urm_treewidth.md to final-set
connected bipartite Grundy total domination. There is no assertion for
prefix connectivity or for any closed-neighborhood variant.

Replay: python3 research/connected_total_grundy_hubs.py; Python 3.12.16.
Brian's independent subset checker verifies both connected and ordinary
optima on all 682 bipartite adjacency matrices of shore sizes 1..3,
with 427,957 reached subsets. Prior-art check 2026-12-08: Scheffler uses
a co-bipartite reduction, not this additive bipartite connector. This is
a scoped literature check, not a priority claim. No Lean verification.
"""
from itertools import product

def edge(a,u,v):
    a[u] |= 1 << v
    a[v] |= 1 << u

def graphs(l,r,bits):
    n=l+r
    a=[0]*n
    for i,j in product(range(l),range(r)):
        if bits>>(i*r+j)&1:
            edge(a,i,l+j)
    b=a+[0]*4
    x,y,p,q=range(n,n+4)
    for j in range(l,n):
        edge(b,x,j)
    for i in range(l):
        edge(b,y,i)
    edge(b,x,y)
    edge(b,x,p)
    edge(b,y,q)
    return a,b

def opt(a):
    n=len(a)
    reached={0}
    g=c=0
    cover=[0]*(1<<n)
    for S in range(1<<n):
        if S:
            bit=S&-S
            cover[S]=cover[S^bit]|a[bit.bit_length()-1]
        if S not in reached:
            continue
        depth=S.bit_count()
        g=max(g,depth)
        if depth>c:
            walk=S&-S
            while (N:=walk|(S&cover[walk]))!=walk:
                walk=N
            if walk==S:
                c=depth
        for u,N in enumerate(a):
            if N&~cover[S]:
                reached.add(S|1<<u)
    return g,c,len(reached)

def test():
    graphs_checked=states=0
    for l,r in product(range(1,4),repeat=2):
        for bits in range(1<<(l*r)):
            a,b=graphs(l,r,bits)
            x,_,u=opt(a)
            y,z,v=opt(b)
            assert x+4==y==z,(l,r,bits,x,y,z)
            graphs_checked+=1
            states+=u+v
    print(f"{graphs_checked} bipartite inputs, {states} reached subsets")
if __name__=="__main__":
    test()
