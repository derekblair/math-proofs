#!/usr/bin/env python3
"""
Private bundles transfer Z-Grundy to ordinary and L-Grundy
==========================================================
Constructions and proofs contributed by Cleveland; crossed review by Peter.

For a simple graph G with n vertices, add two degree-one neighbors p,q
to each original v. For the ordinary variant leave p,q independent,
and for L-Grundy add the edge pq. Then the corresponding Grundy optimum
on the augmented graph is 2n + Gamma_Z(G). The first construction keeps
bipartiteness. In the second, the triangles need not be bipartite.

The ordinary variant uses closed witnesses and closed prior coverage;
L uses closed witnesses and open prior coverage; Z uses open witnesses
and closed prior coverage.

Upper bound. Call {v,p,q} a fully selected triple if all three of its
vertices occur in the sequence. In the ordinary variant v must occur
last in any fully selected triple: once v is chosen both private leaves
are closed-covered and cannot find a new vertex in their closed
neighborhoods. In the L triangle, if v is one of the first two rows,
the open neighborhoods of those two rows cover the entire triangle,
so the remaining private row has no witness. In each case, when the
fully selected v occurs, all of its triangle's or star's own vertices
are already covered by the two private rows. Its witness must be an
original open neighbor. The relative order of fully selected originals
is Z-legal in G: each such witness survives all earlier full originals'
open coverage, and those earlier originals themselves are already
covered via their private rows. Thus there are at most Gamma_Z(G)
fully selected triples. Each other triple contributes at most two rows.

Lower bound. Take a maximum Z sequence in G. Immediately before each
original v in that sequence, choose its two private rows. In the star
case each covers itself; in the triangle the first private row can
witness itself and the second can witness the first. At v use its
original open Z witness: a private row can cover only its own original
among original vertices, and the Z witness is neither v nor a previously
selected original. Finally choose both private rows of each original
not selected, using the same private witnesses. Their own original
has never been selected, and no outside row can cover a private row.
This gives exactly 2n + Gamma_Z(G) legal rows.

Width. Attach a bag {v,p} and {v,q}, or a bag {v,p,q}, to any old bag
containing v. Width is at most max(tw(G),1) or max(tw(G),2), respectively.
Together with the width bound in bipartite_z_grundy_width.py this
transfers the conditional ETH exclusion to ordinary Grundy domination
on bipartite inputs and L-Grundy on general inputs. Nothing is claimed
here for local-L, connected variants, priority, or Lean.

Replay: python3 research/grundy_private_bundle_width.py (Python 3.12.16).
75 labelled graphs of orders 1..4 and 490,635 reached subsets. Targeted
prior-art check on 2026-12-08: see the variants and reductions of Lin
https://www-math.nsysu.edu.tw/~chlin/Publications/Articles/ZGrundy.pdf;
this check did not establish priority.
"""
from itertools import combinations

def add(a,u,v):
    a[u] |= 1<<v
    a[v] |= 1<<u

def bundles(a,triangle):
    n=len(a)
    b=a+[0]*(2*n)
    for v in range(n):
        p,q=n+2*v,n+2*v+1
        add(b,v,p)
        add(b,v,q)
        if triangle:
            add(b,p,q)
    return b

def opt(a,closed_row,closed_cover):
    n=len(a)
    foot=[N|(1<<v if closed_row else 0) for v,N in enumerate(a)]
    cover=[N|(1<<v if closed_cover else 0) for v,N in enumerate(a)]
    C=[0]*(1<<n)
    ok=bytearray(1<<n)
    ok[0]=1
    best=states=0
    for S in range(1<<n):
        if S:
            bit=S&-S
            C[S]=C[S^bit]|cover[bit.bit_length()-1]
        if ok[S]:
            states+=1
            best=max(best,S.bit_count())
            for v,N in enumerate(foot):
                if not S>>v&1 and N&~C[S]:
                    ok[S|1<<v]=1
    return best,states

def test():
    cases=states=0
    for n in range(1,5):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            a=[0]*n
            for i,(u,v) in enumerate(edges):
                if mask>>i&1:
                    add(a,u,v)
            z,s=opt(a,False,True)
            ordinary,t=opt(bundles(a,False),True,True)
            l,u=opt(bundles(a,True),True,False)
            assert ordinary==l==2*n+z,(n,mask,ordinary,l,z)
            cases+=1
            states+=s+t+u
    print(f"{cases} graphs, {states} reached subsets")
if __name__=="__main__":
    test()
