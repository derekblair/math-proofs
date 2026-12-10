#!/usr/bin/env python3
"""
Local L-Grundy and Force(T,D): one-sided triangle transfer
=========================================================
Reduction contributed by Cleveland; crossed checks by Peter and Brian.

For a bipartite graph H=(A,B), make G by attaching a private triangle
(b,p_b,q_b) to every b in B. The optimum is

    Gamma_localL(G) = |A| + 2|B| + URM(H).

Use Scheffler, Definition 23, https://arxiv.org/html/2508.18104v5:
a row v must find a witness in its closed neighborhood and in the current
selected prefix (v included), but not in the open neighborhoods of earlier
rows.

Upper. An over-baseline triple is one with all three rows. Its b must be
last, because otherwise the first two adjacent rows already open-cover
all three vertices in the last private row's closed neighborhood. The two
private rows also open-cover the whole triangle before b in the legal
case. Thus this b must witness an original A vertex selected previously.
For two full triples ordered by their b rows, the earlier b cannot see
the later A witness. The witness edges are consequently a matching with
no alternating cycle: every dependency edge between distinct pairs
points consistently in the order (or every edge in its reverse,
depending on orientation), so a cycle is impossible. There are at most
URM(H) full triangles, with at most two rows for each remaining triangle
and at most |A| original A rows.

Lower. Choose all of the independent shore A first, each witnessing
itself. Take an optimal one-sided total domination order of B in H, of
length URM(H), from the matching witness equivalence in the main note.
Replace each row b by p_b,q_b,b. Row p_b uses itself; q_b uses the
earlier p_b, which is not yet open-covered. Row b uses its original A
witness, already selected but unhit by earlier B rows or private rows.
Append the two private rows of every remaining b. This is a legal local
L-sequence with the asserted number of rows.

Width. Attach one leaf bag {b,p_b,q_b} to an old bag containing b. The
width is at most max(tw(H),2). The main reduction then transfers the ETH
exclusion to general-graph Local L-Grundy Domination. The same exclusion
for Force(T,D) follows from Scheffler's Theorem 24, via the known
complementary size. No bipartite or connected local-L claim: the target
has triangles. No Lean or priority claim.

Replay: python3 research/local_l_grundy_width.py (Python 3.12.16).
682 bipartite matrices including isolates, 1,901,392 reached subsets.
"""
from itertools import product

def edge(a,u,v):
    a[u] |= 1<<v
    a[v] |= 1<<u

def opt(adj, local):
    n=len(adj)
    reach=bytearray(1<<n)
    union=[0]*(1<<n)
    reach[0]=1
    best=vis=0
    for S in range(1<<n):
        if S:
            bit=S&-S
            union[S]=union[S^bit]|adj[bit.bit_length()-1]
        if not reach[S]:
            continue
        vis+=1
        best=max(best,S.bit_count())
        for i,N in enumerate(adj):
            row=1<<i
            if S&row: continue
            witnesses=((N|row)&(S|row)) if local else N
            if witnesses&~union[S]:
                reach[S|row]=1
    return best,vis

def test():
    count=states=0
    for l,r in product(range(1,4),repeat=2):
        for mask in range(1<<(l*r)):
            a=[0]*(l+r)
            b=[0]*(l+3*r)
            for i,j in product(range(l),range(r)):
                if mask>>(i*r+j)&1:
                    edge(a,i,l+j)
                    edge(b,i,l+j)
            for j in range(r):
                p=l+r+2*j
                edge(b,l+j,p)
                edge(b,l+j,p+1)
                edge(b,p,p+1)
            t,u=opt(a,False)
            z,v=opt(b,True)
            assert t%2==0 and z==l+2*r+t//2,(l,r,mask,t,z)
            count+=1
            states+=u+v
    print(f"{count} inputs, {states} reached subsets")

if __name__=="__main__":
    test()
