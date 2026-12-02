# Rings of actual dyadic-free two-poles: smaller-graph restrictions

Write D={4,8,16,…}. A two-pole is a finite simple connected graph with
two distinct marked vertices of degree exactly two and every other
vertex of degree at least three. Its terminal spectrum S consists of
the lengths of all simple paths between its marked vertices. Here
"dyadic-free" excludes every simple cycle length in D. For integer k,
kS denotes the k-fold Minkowski sum, not {ks:s∈S}. In particular
different copies may contribute different paths; 0S={0}.

## Ring lemma

Take k≥2 pairwise disjoint dyadic-free two-poles, with consistently
labelled input and output ports. From output of copy i to input of
copy i+1, indices cyclically, use either one edge or one identification
of the two port vertices. If exactly j joins are edges, the graph has
order M−(k−j), where M is the sum of the copy orders. It is simple if
the ports within any copy are nonadjacent and have no common neighbor
(the latter assumption is stronger than needed for this particular
operation). Every fusion has four distinct neighbors, every linked
port reaches degree three, and every other vertex retains its degree.
For k=2 the two joins involve distinct ports; there is no collapsed
cycle or duplicate edge in the literal graph (the contracted ring has two distinct seam labels).
The all-edge variant needs no restriction on port distance.
For k=1, a single edge is instead legal if its ports are nonadjacent.

Any simple cycle that uses a joining edge or genuinely crosses between
copies at an identified vertex must traverse the entire ring. Indeed,
any visited copy has only two attachment vertices, and a simple cycle
cannot turn back through the same vertex; the two external directions
therefore continue around all seam indices. Cycles using only one
copy retain their original length, including when they pass both ports
without crossing. Therefore all nonlocal lengths form precisely the
sum of the k actual terminal spectra, plus j. Conversely every choice
of simple terminal path in each disjoint copy gives a simple cycle
after the joins. Each identification is across one unique pair; path
vertex sets across different copies do not meet except at those
intended endpoints. This argument also treats the two-copy case where
both joins are identifications: the two internal paths meet only at
their two fused endpoints.

Alternatively subdivide exactly one of the k joining edges in the
all-edge ring. This changes the offset to k+1, gives order M+1, and
leaves one degree-two defect. Take two disjoint copies and identify
only the defect vertices. The graph has minimum degree at least
three and order 2M+1. No simple cycle can cross the unique shared
vertex from one copy into the other and back, so the same nonlocal
length formula applies. The defect is previously new and its four
neighbors in this final construction are distinct.

In a minimum-order counterexample of order N, whenever a ring repair
has order <N it must have a dyadic cycle, which cannot lie in an
original pole. For unmatched disconnected exterior components X,Y
of orders n,m, N=2(n+m)+13. See the [preceding branch analysis](../erdos-gyarfas-unmatched-125/PROOF.md) for the exterior geometry, the terminal distance at least three, and the inherited four required and four forbidden single offsets used below. Consequently
rS_X+sS_Y+j must hit D whenever r+s=k≥2, 0≤j≤k and
rn+sm−k+j<N, and it must hit D for j=k+1 whenever
2(rn+sm)+1<N. In particular both mixed triplications (r,s)=(2,1),(1,2)
and the balanced quadruplication (2,2) give all their 0…k
offsets, for all n,m. These are stronger than the original two-pole
joint repairs alone. The all-order statements make no claim that
arbitrary abstract spectra satisfying them are realizable.

## Phase and congruence obstructions

Fix one pole of order n, set A=min S+1, B=max S+1 and K=floor((N−1)/n).
For each integer 1≤k≤K its all-edge ring is smaller, so k(S+1)
contains a power of two. Therefore the interval [kA,kB] contains a
power of two. Let ρ_K be the largest ratio of adjacent sorted
values, including the wrap to 2, in the finite mantissa set
{ k/2^floor(log2 k) : 1≤k≤K }, which starts at 1.
The arc [log2 A,log2 B] modulo 1 meets all phases −log2 k.
If log2(B/A)≥1 there is nothing to prove. Otherwise the complementary
arc has no required phase and length at most the maximum cyclic gap
log2 ρ_K; reflection of the mantissa phases does not change that gap.
Thus
     B/A ≥ 2/ρ_K.
For example K=3 or 4 gives 4/3, K=5 gives 3/2, and K=7 gives 8/5.
As K grows, the mantissas contain denser dyadic grids (take all
integers in [2^a,2^{a+1}−1] for 2^{a+1}−1≤K), hence this lower
bound tends to 2. If S is constant modulo an odd q with 3≤q≤K,
the q-copy all-edge ring has every nonlocal length divisible by q,
contradicting smaller-order minimality. In particular a pole with
3n<N has at least two terminal path residues modulo 3.

For any standalone dyadic-free two-pole, even if the terminals are
adjacent and without any minimality setting, B<2A gives a genuine
minimum-degree-three dyadic-free graph by a suitable all-edge ring.
Choose a sufficiently large power d so the interval (d/A,2d/B)
has length >1, and choose an integer k≥2 from it. The new
nonlocal cycle lengths lie strictly between d and 2d by construction.
One bounded choice is the smallest power d>AB/(2A−B), for then
k=floor(d/A)+1 works and k≤floor(2B/(2A−B))+1.
Conversely, given an Erdős–Gyárfás counterexample, start with a
path of arbitrary prescribed length ℓ≥1 and put an independent copy
of the counterexample at each path vertex, joined by one bridge to
a chosen root of that copy. Endpoints have degree two, interiors
degree three, and every other vertex remains at least cubic.
The only terminal path has length ℓ and every cycle stays within
a pendant copy. Thus counterexamples are equivalent to narrow terminal
ranges in this **connected, not necessarily biconnected** two-pole
class, including prescribed terminal distance ≥3. García discusses
the raw condition max S<2 min S and a possible splice construction
in [arXiv:2609.04686, §6, after Prop. 6.2](https://arxiv.org/html/2609.04686#S6).
The ring here uses the slightly wider regime B<2A. The converse
does not address any definition that requires biconnected poles.
No priority claim is made about the abstract ring procedure or the restricted consequences.

## Unmatched poles have ≥4 distinct lengths, and often ≥5

Use the established single hits j=0,1,2,4 and forbidden single
offsets 3,5,6,8; every portal path has length ≥3. The +1 witness
is odd, the others even. D and D−2 are disjoint on lengths ≥3,
as are D−2 and D−4; D intersects D−4 exactly in {4}.
Thus at least three lengths are necessary; if exactly three then
S={4,2^e−2,2^f−1} for e,f≥3 (3 is ruled out by +5).
The mixed-parity contributions to 2S+1 are 4+2^f and
2^e+2^f−2, neither a power (modulo 8 and ≥12).
Same-parity pairs give odd results. But 2S+1 is forced by the
two-copy ring, whose order is 2n−1<N. Thus every pole has ≥4.

For a pole of order n whose other pole has order m, additionally
assume n−m≤5. This includes the smaller pole, and both poles when
their orders differ by at most five. The two-copy ring with one
subdivision, doubled at the midpoint, has order 4n+1<N, and
the three-copy ring with all edges has order 3n<N.
The unshifted three-copy ring is smaller too. Suppose exactly
four distinct lengths.

If 4 is absent, the four hits come from distinct lengths of the
form S={D,E−1,F−2,H−4}, with D,E,F,H powers at least 8.
Here D≥16 because path length 8 is forbidden by +8; H≥16
because H−4 cannot be 4. The hit 2S+1 must use the odd path
E−1; pairing it with F−2 or H−4 is ruled out modulo 8, and
pairing with D forces E=D. Similarly 2S+3 forces F=D.
Then all S are multiples of 16 minus deficits from {0,1,2,4}.
Every triple sum is above 32; if it is a power it is divisible
by 16, requiring total deficit zero because the maximum
deficit is 12. The only zero-deficit sum is 3D, not a power,
contradicting 3S+0.

If 4 is present, write S={4,D−2,E−1,c} where D,E≥8.
If c is even, 2S+1 can only come from c and E−1:
the other even partners are ruled out modulo 8. Thus c=F−E
for a power F>E. Now 2S+3 can only use (D−2,E−1),
forcing D=E; the pair with c gives F+2, and the pair with 4
gives E+6. The four residues modulo 8 are (4,6,7,0).
The only multiset triple residues that can give a power after
+3 are (0,6,7) and (7,7,7), producing F+D and 3D, respectively.
Both are nonpowers. If c is odd, the odd-even possibilities
for 2S+1 must use c because E−1 with 4 or D−2 already fails.
The pair with 4 is also forbidden because c+5 is an old forbidden
shift. Hence c=F−D+1 with power F>D. The residues are (4,6,7,1).
For 3S+3 the only possible residues are (1,6,6) and (7,7,7),
producing F+D and 3E. Neither is a power. All these triple
sums exceed 8 so the modular restriction loses no dyadic.
This contradiction proves ≥5. In particular whenever both orders
are comparable as stated, at least five **actual distinct** terminal
path lengths are mandatory in both components.

This note does not resolve the full conjecture and does not claim
the general existence of any dyadic-free two-pole. The source
controls mechanically check offsets, residue tables and phase samples.
