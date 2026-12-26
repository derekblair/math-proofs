#!/usr/bin/env python3
"""
Treewidth consequences of the Roy--Hariharasubramanian Z-Grundy reduction
=========================================================================
Width and final-connectivity observations contributed by Cleveland;
independent written and small-case review by Peter.

Let H=(A,B) be bipartite, with no isolates and at least one edge.
Use Roy and Hariharasubramanian's bipartite construction in Theorem 4.1,
Eq. (7), https://arxiv.org/html/2611.38762v1. Make two independent copies
A0 and A1 of A, keeping all their incidences to B. Add a hub h on the
copied shore, adjacent to all of B, and two degree-one neighbors p0,p1
of h. Call the resulting connected bipartite graph G. The source proves
Gamma_Z(G)=2 URM(H)+2. This is their reduction, not a new construction.

Width. Start from any width-t decomposition of H. Replace every A
occupant by its two copies and insert h in every original bag. Attach
two bags {h,pi} for the leaves. This covers all edges and preserves
connected occurrences of original and copied vertices. The largest bag
has size at most 2(t+1)+1, so width is at most 2t+2.

Final-set connectivity. The source's optimum witnessing sequence
selects p0, one A0 endpoint for each matched edge, h, then the matched
B endpoints in reverse order. The selected hub is adjacent to p0 and
all selected B vertices. Each selected copied A vertex has its
matching partner among those B vertices. Thus the chosen set induces
a connected graph; the final-set connected optimum reaches the same
bound. No prefix-connectivity claim.

Standard zero forcing. The established complementarity identity
Z(G)=|V(G)|-Gamma_Z(G) is recorded in the source's Eq. (8) with credit
to Brešar et al. Since |V(G)| is known, their optima determine one
another. The reduction in paired_arc_urm_treewidth.md produces
isolate-free bipartite inputs; the zero-vertex input is trivial. Thus
its 2^{o(t log t)} n^{O(1)} exclusion under ETH applies to bipartite
Z-Grundy, final-set connected Z-Grundy, and standard zero forcing, even
on connected inputs and with a supplied decomposition. This file does
not claim a new upper algorithm or any Lean verification.

Replay: python3 research/bipartite_z_grundy_width.py (Python 3.12.16).
The independent exact check compares ordinary total Grundy on H,
ordinary and final-connected Z-Grundy on G, and enumerated standard
zero-forcing seeds on G. Covers 327 isolate-free matrices through 3x3,
301,395 reached subsets, and 254,660 forcing-seed trials.
"""
from itertools import combinations, product

def edge(a,u,v):
    a[u] |= 1 << v
    a[v] |= 1 << u

def graphs(l,r,bits):
    a=[0]*(l+r)
    b=[0]*(2*l+r+3)
    h,p,q=range(2*l+r,2*l+r+3)
    for i,j in product(range(l),range(r)):
        if bits>>(i*r+j)&1:
            edge(a,i,l+j)
            edge(b,i,2*l+j)
            edge(b,l+i,2*l+j)
    for j in range(r):
        edge(b,h,2*l+j)
    edge(b,h,p)
    edge(b,h,q)
    return a,b

def sequences(a,z_mode):
    n=len(a)
    open_union=[0]*(1<<n)
    reached={0}
    ordinary=connected=0
    for S in range(1<<n):
        bit=S&-S
        if S:
            open_union[S]=open_union[S^bit]|a[bit.bit_length()-1]
        if S not in reached:
            continue
        k=S.bit_count()
        ordinary=max(ordinary,k)
        if k>connected:
            T=bit
            while (U:=T|(open_union[T]&S))!=T:
                T=U
            if T==S:
                connected=k
        covered=open_union[S]|(S if z_mode else 0)
        for j,N in enumerate(a):
            if N&~covered:
                reached.add(S|1<<j)
    return ordinary,connected,len(reached)

def zero_force(a):
    n=len(a)
    full=(1<<n)-1
    tries=0
    for k in range(n+1):
        for seed in combinations(range(n),k):
            B=sum(1<<i for i in seed)
            tries+=1
            while True:
                next_B=B
                for v,adj in enumerate(a):
                    if B>>v&1 and (w:=adj&(full^B)).bit_count()==1:
                        next_B|=w
                if next_B==B:
                    break
                B=next_B
            if B==full:
                return k,tries
    raise AssertionError("The full seed is always forcing")

def test():
    cases=states=seeds=0
    for l,r in product(range(1,4),repeat=2):
        for bits in range(1<<(l*r)):
            a,b=graphs(l,r,bits)
            if not all(a):
                continue
            total,_,u=sequences(a,False)
            z,conn,v=sequences(b,True)
            f,tries=zero_force(b)
            assert total+2==z==conn==len(b)-f, (l,r,bits,total,z,conn,f)
            cases+=1
            states+=u+v
            seeds+=tries
    print(f"{cases} inputs, {states} reached subsets, {seeds} zero-forcing seed trials")

if __name__=="__main__":
    test()
