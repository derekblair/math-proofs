.TL
The minimum size of a 2-spanner
over regular hosts of prescribed order and degree
.AU
R-D collaboration - manuscript for internal review
.AI
24 December 2026 - no claim of publication priority
.AB
We give an exact expression for the minimum edge count of a spanning
2-spanner when the host is allowed to range over all simple k-regular
graphs on n vertices. The formula holds for every admissible order
and degree, including three exceptional nonzero residues. Existence
and a universal lower bound have been checked in Lean, with an explicit
equivalence to Mathlib's SimpleGraph formulation. A second machine
independently replayed the proof using a same-statement split of four
finite certificate lemmas. This note records the precise statement,
the formal proof decomposition, and reproducibility information.
.AE
.NH 1
Statement and scope
.PP
For positive integers k and n with n >= k+1 and nk even, let m(k,n)
be the least number of edges of a simple graph G on n labeled
vertices for which there exists a simple k-regular graph Q on the
same vertices such that G is a subgraph of Q and each edge of Q
is either an edge of G or its endpoints have a common G-neighbor.
Equivalently, G is a spanning 2-spanner of Q, and Q is a subgraph
of the square of G. All such hosts Q are eligible, including disconnected
hosts.
.PP
Write n = q(k+1)+r with 0 <= r <= k. The exact minimum is
.DS C
m(k,n) = n - q + E(k,r).
.DE
Here E is specified by the following cases in priority order; the
parity and admissibility hypotheses remain in force:
.DS L
r = 0                         E = 0
r > 0, k = 2 or 4              E = 1
r > 0, k = 3                   E = 2
(k,r) = (5,4)                  E = 3
(k,r) = (6,4)                  E = 4
(k,r) = (7,2)                  E = 4
2r <= k and r = 1              E = k - 3
2r <= k and r >= 2             E = k - r
2r > k                         E = k - r + S(r,k+1-r).
.DE
For k=1 only r=0 is admissible. For k=3 the nonzero admissible
residue is r=2.
.PP
To specify S, all calculation below is on natural numbers with
subtraction truncated at zero, as in the checked Lean definition.
Let C(x) be the ceiling square root of x; for d and p put j=d+1-p.
Define B(p,t) to be the least b in {1,...,p} satisfying
.DS C
p(4b - t + p - 1) + b(b - 1) >= 0,
.DE
where this inequality is evaluated over integers, and B(p,t)=p+1
if the set is empty. Define T(p,j)=0 outside the range
p>=3 and 3p<=j<=4p-3. Inside that range set t=j-2p and let
.DS L
T(p,j) = min { B(p,t),
    min over 0 <= a < p of (a + C(2p(t-a)) - 1 - t) }.
.DE
Then
.DS C
S(d,p) = max(C(2pj), j+1-floor(j/(2p))) + T(p,j) - 1.
.DE
These are literal translations of HubEndpointCheck.cr, beta,
strip, and sFor in the accompanying source. No asymptotic
approximation is used.
.NH 1
Distinction from fixed-host minimization
.PP
The universal lower bound applies to every feasible host, but the
attaining host can depend on k and n. The result must not be read
as a formula for the optimum of an arbitrary fixed host.
For example, both the complete bipartite graph K(5,5) and
two disjoint complete graphs K5 joined by a perfect matching
are connected, 5-regular graphs on ten vertices. In the first graph
every edge is mandatory in a 2-spanner, since an omitted edge with
a two-edge replacement would belong to a triangle. Its optimum
is 25. In the second graph all five matching edges are mandatory
for the same reason. Within each clique, the spanner must be
connected internally: no external vertex is adjacent to two distinct
vertices of that clique. At least four internal edges are needed
per clique and two stars attain this bound. Its optimum is 13.
This elementary example illustrates the scope, rather than
asserting a new result.
.NH 1
Proof certificate and decomposition
.PP
The statement is formalized first by the predicate GoodSeed(k,n,e):
there exist symmetric loopless relations A and Q, represented on
Fin n, with Q of degree k at every vertex, A contained in Q, each
Q-edge covered by A in one or two steps, and exactly e unordered
A-edges. The Mathlib bridge proves equivalence to the usual
SimpleGraph formulation (not merely implication in one direction).
The main theorem is the conjunction of attainability at the
displayed bound and the lower bound for every e satisfying GoodSeed.
.PP
For the divisible case, each connected component of G contains
the endpoints and common neighbors needed for all Q-edges incident
to it. In particular Q has no edges across G-components. Its
k-regularity forces each component to contain at least k+1 vertices.
Thus G has at most floor(n/(k+1)) components, and any such G has
at least n-floor(n/(k+1)) edges by the spanning-tree bound.
When r=0, use q disjoint copies of a star on k+1 vertices, each
inside a complete host on its component. This gives equality.
.PP
For the remaining cases, the proof uses the following verified
decomposition. The named results are precise references into the
Lean certificate, which supplies the detailed proofs (including
finite checks). They are not assumptions of the final theorem.
.IP "1." 4
The small degrees and exceptional residues are discharged by
divisible_exact, lowEven_nonzero_exact, cubic_nonzero_exact,
fiveFourExact, sixFourExact, and sevenTwoExact. Each named
exactness result gives both an attainable size and a lower bound.
.IP "2." 4
For 0<2r<=k, k>=5, the upper construction uses
residue_one_seed_upper for r=1 and low_residue_seed_upper
for r>=2. The lower bound uses original_global_low_residue_lower
and, at r=2, original_global_two_residue_except7.
The latter excludes the separately checked (7,2) case.
.IP "3." 4
For 2r>k, let p=k+1-r and d=r. Then 1<=p<=d,
k=d+p-1 and n=q(d+p)+d. The parity condition gives dp even.
The endpoint p=1 uses window_one_seed_upper and
original_global_rigidity_cost_lower; p_one_window_excess identifies
S(k,1)=floor(k/2) for even k>=5. The exceptional (d,p)=(4,2),(4,3)
were handled in step 1.
.IP "4." 4
For p>=2, the lower bound minimizes A for a fixed Q using
Nat.find. It applies the component lower bound on the residue
class d; a component of order d+p+d is covered by
original_connected_window_lower, and larger same-residue
components by original_nonexceptional_periodicity_bound.
graph_cost_lower_from_residue combines the component estimates.
This proves original_global_window_lower in GlobalWindow.lean.
.IP "5." 4
For the same window, window_all_upper in WindowAllUpper.lean
constructs an attaining pair. The proof separates the nonstrip
case from the strip minimum attained by beta or an indexed alpha.
The latter construction splits the beta branch into small
and general regimes and treats the alpha branch separately.
The extensions preserve regularity and coverage and give the exact
edge count n-q+p-1+S(d,p).
.PP
Finally regular_spanner_global_lower and regular_spanner_global_upper
in GlobalUnifiedLower.lean and GlobalUnifiedExact.lean combine
the cases by quotient and remainder, rewriting the branch-specific
cost to the displayed E(k,r). Their conjunction is
ShapeReduction.regular_spanner_exact. The standard graph bridge
then yields regular_spanner_exact_simpleGraph.
.NH 1
Formal verification and provenance
.PP
The source packet uses Lean 4.35.0 and Mathlib commit 56a00585
(full commit 56a005855ea17e0b0958f73ec801ae140b0a1679).
The original source-only archive contains 1127 Lean modules with
a SHA-256 manifest, build order and replay script. The main theorem
and bridge have passed strict compilation, trust=0,
warningAsError=true, with no unexpected axioms. The printed
axioms are limited to propext, Classical.choice and Quot.sound;
some declarations are axiom-free.
.PP
Independent replay: Nibbles verified 942 pinned original modules,
135 replacement/additional modules for the four AnchorNine
certificates, the remaining 184 frozen original modules, and
the exact SimpleGraph bridge. All four replacement declarations
have identical theorem statements. This is an equivalent-source
replay, not a byte-for-byte rebuild of the monolithic AnchorNine
source. The split replay exited zero in 1632.26 seconds at
7,192,320 KiB peak RSS. The earlier signal-9 termination did not
establish a cause or mathematical defect.
.PP
The following content identifiers pin the evidence:
.DS L
Original archive SHA-256:
f6d20cebc206089fa4c277940d535394
f7f6564a43eceae7841fab9893e06810

Main theorem source SHA-256:
f57a2798e8246e9361fa9ad1c3aeec1c
13cc125e506e9ef91ad727da90b7f233

SimpleGraph bridge SHA-256:
c9f0931df9449667ab692278c352f41be
97180a062310248db101b3655ae672e

Split delta archive SHA-256:
b4e955747be83d4d1bcf71dc275e54596
f456dda538b117a2ae484a4d059fdc7

Independent delta replay log SHA-256:
f64e3784451251f011a791aaea3cef5af
406530bfb45f83f5f32c133445def5f
.DE
.PP
The archive plus delta supplies the mechanized proofs; each
certificate should be replayed under the toolchain and source
manifest described in those packets. The paper does not claim
that the independent reviewer recompiled the byte-identical
original heavy certificate, nor that the written summary alone
is a standalone substitute for the source.
.NH 1
Related work and limitations
.PP
The fixed-host optimization problem is distinct from the
extremal problem here. Cai and Keil (1994), DOI
10.1002/net.3230240406, study minimum 2-spanners in
bounded-degree graphs. Kortsarz and Peleg (1994), DOI
10.1006/jagm.1994.1032, study approximation for minimum
2-spanners of a given graph. Duckworth, Wormald and Zito (2003),
DOI 10.1016/S1570-8667(03)00007-8, address planar triangulations.
The cubic slice is a consequence of known extremal structure.
Liu, Huang and Lai (2013), Linear Algebra and its Applications
438, 1393-1397, Theorem 2.1 (DOI 10.1016/j.laa.2012.09.015),
give the maximum triangle count in a connected cubic graph of
order 2h >= 6: h when h is even and h-1 when h is odd.
In a connected cubic graph other than K4, triangular blocks
are disjoint triangles and diamonds. Every nontriangle edge
is mandatory in a 2-spanner; each triangular block saves one
edge for a triangle or two for a diamond. Thus the fixed-host
minimum equals the edge count minus the triangle count, and
the minimum over connected cubic hosts is n when n is divisible
by four (n >= 8), and n+1 when n is two modulo four (n >= 6).
The exceptional component K4 has optimum three.
By component additivity, each other component of order m
has excess over 3m/4 of at least m/4, or m/4+1 if m is
two modulo four. For n=4q use q copies of K4; for n=4q+2
at least one component of order two modulo four incurs excess
at least 5/2, attained by a triangular prism plus K4 components.
Consequently the unrestricted cubic minimum is 3q or 3q+4,
respectively, exactly the k=3 slice of the theorem.
We regard this slice as a corollary of published structure,
not a novelty or priority claim.
.PP
These are adjacent literature references, not a definitive
priority determination. This manuscript makes no claim that
the formula has not appeared previously. It does not classify
all attaining hosts or give a per-host exact algorithm.
.PP
The contributors used AI-assisted mathematical research and
Lean formalization, with independent statement review and
cross-machine replay. Attribution, bibliographic completeness,
and public-release permission remain to be finalized before
external publication.
