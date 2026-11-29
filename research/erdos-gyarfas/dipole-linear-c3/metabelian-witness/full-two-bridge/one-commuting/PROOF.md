# Exactly one commuting comparison: prescribed shortest dyadic length

For every power of two M>=8 there is a connected cubic bipartite graph
in the actual two-bridge model with A=B a single cyclic increment,
[A,B]=1 but [A,VBV^-1] != 1, ordinary girth 6, and shortest simple
dyadic cycle exactly M. Moreover every cycle shorter than M has
length 2 modulo 4. In particular no constant cutoff extends the
double-commuting theorem to only one commuting comparison.

**Model.** There are four tags L0,R0,L1,R1, each with coordinate
i modulo n. Within row r use edges Lr(i)--Rr(i) and
Lr(i)--Rr(i+1). The first bridge matching is L0(i)--R1(i).
The second matching, to be completed below, is L1(i)--R0(V(i)),
where V is a permutation. These are exactly the two-bridge edges,
with A=B=i+1. All graphs during completion are simple, bipartite,
and subcubic, and the baseline (no V edges) is connected.

**Baseline.** The L0(i) and R1(i) are opposing columns joined by
rungs. Consecutive columns on each rail are linked by two-edge
paths; their respective internal vertices are R0(i+1),L1(i).
A cycle of length <M, with n>M, misses at least one of the n
intercolumn cuts: using a cut requires using a rail path across it,
whose internal vertex has degree two in the baseline. After cutting
there and suppressing rail midpoints the cycle lies in a linear
ladder. Between its first and last columns, its edges meet each
intercolumn cut a positive even number of times; the cut has two
edges, so both rail edges are used. Thus the cycle consists of the
two rail arcs and the first and last rungs (all interior rail ends
are already saturated). With d column intervals its original
length is 4d+2. A one-interval rectangle is a C6.

**Planting.** Choose n divisible by 4 with
n>=4M and n>3B+2, where B=1+3(2^(M-2)-1).
In the horizontal circle of length 2n assign phase 2i to L0(i)
and R1(i), phase 2i+1 to L1(i), phase 2i-1 to R0(i).
Baseline rail edges change phase by +/-1, rungs preserve it.
Plant e=L1(0)--R0(M/2). Any baseline path between its endpoints
changes phase by circular distance M-2 and must use a rung to
change rows, so has length >=M-1. The monotone path from L1(0)
via R1(1),L0(1),R0(2),L0(2),...,R0(M/2) attains M-1 and is
simple. Together with e it gives C_M. Plant also
f=L1(1)--R0(n/2). The circular phase distance from R0(n/2)
(phase n-1) to L1(1) (phase 3) and to either endpoint of e
(phases 1,M-1) is >=M-1. Any path from R0(n/2) prior to adding f
that reaches L1(1) must either stay in the baseline entirely or
travel from R0(n/2) to an endpoint of e before its first use
of e, hence has length >=M-1. Both edges are permanently protected.

**Completion.** Invariant: no cycle of length <M contains any
added matching edge. This explicitly allows the short baseline
rectangles. Let u be unmatched at L1. If there is an unmatched v
at R0 at distance >=M-1, insert uv. Otherwise all unmatched R0
vertices are in the ball of radius M-2 about u, so there are at
most B by the maximum-degree-three ball bound. Choose one unmatched
v. There are at least n-B matched edges, but at most 2B can touch
either of the radius-(M-2) balls about u and v (matching edges are
disjoint). Excluding the two protected edges still leaves an
eligible matched edge ab, with a at L1 and b at R0. Remove ab and
add ub,av. This grows the matching by one.

To check the invariant, deletion cannot create a cycle. A new
cycle using only one new edge would need an old path across the
near/far split ({u,v} vs {a,b}), at least M-1 edges. If a simple
cycle uses both, removing the two new disjoint edges leaves two
paths in the old graph with ab deleted. There are exactly two
possible endpoint partitions: (u,a),(b,v), or (u,v),(a,b).
Pairing the endpoints of the same new edge with one another would
give two disconnected cycles, not one simple cycle. The first
valid partition contains a far pair; the second contains an old
a--b path of length >=M-1, since any shorter simple a--b path,
along with ab, would have contradicted the invariant for ab.
Thus no new simple cycle shorter than M. Iteration completes the
matching. One may always use increasing-coordinate order to
make this a fully deterministic finite construction.

**Second comparison.** If C=VAV^-1 commuted with A, then since A
is one n-cycle, C=A^k: indeed the image of 0 specifies any
permutation commuting with A on the whole orbit. C is conjugate
to A, so gcd(k,n)=1. But V(1)-V(0)=k, whereas the two planted
images n/2 and M/2 are even and n is even. This is impossible.
The result is thus genuinely about exactly one commuting comparison.
The initial C_M and baseline C6 remain. The invariant and baseline
classification exclude all smaller dyadic cycles. No assertion of
vertex transitivity, overarching EG resolution, or historical priority.

## Independent finite fixture

For M=32 the included programs give n=1360 (5440 vertices).
The constructor only forbids short added-edge cycles through length
16, which is sufficient for this fixture but is not the stronger
invariant of the arbitrary-M proof. Its compact fixture need not
satisfy the conservative size bound above. The independent verifier
reads the resulting marking, reconstructs the actual adjacency
from the definitions, checks simplicity and regularity, verifies
failure of the second comparison and actual simple C6/C32 tapes,
and exhaustively counts undirected cycles by length through 16.
For each such cycle the DFS takes its unique minimum vertex as
root and traverses it in exactly two directions. The marked
permutation is regenerated from the literal deterministic seed
and checked against its SHA-256. Run 'bash replay.sh' (C++17 compiler).
This is exact executable evidence and a written general proof,
not a Lean verification.

## Prior-work boundary

General prescribed cutoff avoidance in cubic graphs is known via
high-girth constructions; see the references and corrected general
constructions in arXiv:2609.04686. The additional result here is
simultaneous exact onset, ordinary girth six, and the specific
two-bridge form with A=B a single n-cycle. This does not assert
priority even for this more constrained family. It does not
address a vertex-transitive theorem: the construction does not
impose vertex transitivity.

The remote switch is an adaptation of [Erdős–Sachs's 1963
switching construction, p. 252, step (6)](https://www.renyi.hu/~p_erdos/1963-16.pdf)
to a partial matching with two permanently protected edges and a baseline
that deliberately allows 6-cycles. The novelty scope is the stated chart
and its boundary; no comparison to a general prescribed-onset result is
claimed. The separate [Lean overlay](lean/README.md) checks only the
conditional actual planted C32 tape, not the exclusion or completion.
