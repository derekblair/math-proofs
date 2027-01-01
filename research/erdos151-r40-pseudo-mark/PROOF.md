# The R40 pseudo-mark: 12 low-lone marks and a degree-eight vertex of lone degree five

**Theorem.** Let Q be induced on 40 vertices of an ambient K4-free graph G. Suppose 12 distinct marks have ambient-lone degree at most four within Q, and a further vertex z has ambient-lone degree five and Q-degree at most eight. Then Q has an ambient-free 10-set: a set containing neither a G-triangle nor an edge that lies in no triangle of G. If z instead has lone degree at most four, the ordinary generic thirteen-mark theorem applies.

This is a separate relaxation, not a statement that suitable z is forced in every support-34 core. At order 62, an independently legal D≤22 three-anchor cut with 12 surviving actives and this one surviving nonactive can now be completed. The prior two-anchor R47 theorem is separate.

## Prior inputs and unchanged reductions

Use the [published R40-13 proof at #179 head 7fb2c90](https://github.com/derekblair/math-proofs/blob/7fb2c9055fdf3fb7f1c7b93ff5c47fd94268515d/research/erdos151-r40-generic-thirteen-marks/PROOF.md) for the ordinary graph-to-color reduction and its verified star restoration caps. Specifically the maximum Q-degree exceeding 9 gives a free10 open neighborhood, and Palomar's pinned [noncolorable H10 routine](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/ThroughTen.lean#L1030-L1120) handles the no-good-coloring case under R(3,8)≤28 and its H4 seven-vertex link extension, independently [exhaustively checked](../erdos151-r47-fifteen-low-lone-vertices/PROOF.md). The graph P of nonlone Q-edges contains all Q-triangles. A good red/blue edge coloring of P (neither color has a monochromatic triangle), after inserting every ambient lone edge into both colors, yields triangle-free colors with no independent 10-set whenever Q has no ambient-free 10-set. By R(3,9)=36 their degrees are 4..9, and [Goedgebeur–Radziszowski Tables 4–5](https://arxiv.org/pdf/1210.5826) give at least 161 edges in each. Denote the sum of color edge counts by E, number of lone Q-edges by m, and number of edges of P by t=E−2m. Thus e(Q)=E−m.

The same table argument as the published proof uses 13 vertices marked by combined cap d_Q+l≤13. This cap holds also for z. Write h=13−d_Q−l at each of the 13, H=Σh, and B for the combined degree deficit from 18 across the 27 unmarks. The exact bounds unchanged from that source are:
```
169+8H≤24E−7600,        2E≤655−H,        B+H=655−2E,
E ∈ {324,325,326,327}, H≤3; E324 implies H=0.
```
For every residual vertex the sum of its two color neighborhoods' degree deficiencies from 9 is at least 334−E. It can receive at most the combined deficiency per Q-neighbor, since each color contributes one part at most once. If an unmark has at most one marked neighbor, the maximum possible sum is 5+(655−2E). The lone cross-edge allowance is now 12·4+5=53, and nonlone cross edges incident with unmarks are at most B, since d_Q−l≤18−d_Q−l.

## The endpoints E327 and E324

At E327 each unmark needs two marked neighbors: at most one contributes ≤6<7. Thus at least 54 cross edges are needed; the new upper bound 53+B≤54 must be exact. Hence H=0, B=1, and every unmark has d_Q=9, because equality of the nonlone incidence count with B forces equality in d_Q−l≤18−d_Q−l at every unmark. Since H=0, every ordinary mark has d_Q=9,l=4, while z has d_Q=8,l=5. That is a single odd unit of total Q-degree deficit relative to 9-regularity, violating the handshake identity.

At E324, H=0 again gives those exact marked degrees. Their total P-degree is 12·5+3=63. Because z has d_Q eight, e(Q)≤179, so m≥145. As 2t≥63, m≤146. For m145, t34 and unmarked P-degree sum five; for m146, t32 and unmarked P-degree sum one. Mantel on the triangle-free P-links bounds the sum of link-edge counts on ordinary marks by 72, at z by at most two, and at unmarks by at most floor(5²/4)=6 or floor(1²/4)=0. Thus triangles number ≤26 or24, respectively. In a good coloring minimizing blue nonlone edges, at least t−(number of triangles)≥8 edges are singly flippable and all red (every unflippable edge is the unique minority in some triangle). Their pairwise co-triangular conflict graph is triangle-free: three pairwise incident red edges form a red triangle, impossible, or a star whose three co-triangular pairs make a K4. Hence R(3,3)=6 supplies three nonconflicting flips, all simultaneous because at most one flipped edge lies in any triangle. The allowed blue nonlone count width is E−322=2 (both augmented edge counts≥161), contradiction.

## Degree ledger for E325/326

For only the ordinary 12 marks let α=4−l, β=9−d_Q, and put A=Σα, C=Σβ. Write h_z=8−d_Q(z)≥0. Then
```
d_P(mark)=5+α−β,       d_P(z)=3−h_z,       H=A+C+h_z≤3,
total Q-degree deficit Q0=360−2(E−m),
total lone-degree deficit L0=296−2m,
unmarked P-degree sum U0=(L0−A)−(Q0−1−h_z−C).
```
The subtraction follows because each unmarked vertex has both degree caps nine and d_P=d_Q−l. Both residual raw deficits in parentheses are nonnegative. In particular, U0≤L0. Here e(Q)≤179 and m≤148 force (E,m)=(325,146/147/148) or (326,147/148).

A minimal not-four-colorable induced graph K is 5-chromatic, biconnected and of minimum degree four, by the standard vertex-extension/cut-vertex arguments. The [audited archived critical census](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-eleven-active-residual/PROOF.md) and published Jensen–Royle/Nenov lower orders require |K|≥11 and rule out **both** orders 11 and 12 with ≤26 edges, whenever Δ≤8 (all graphs below). The searches exhaust n11 with 22–26 edges and n12 with 24–26, biconnected with min degree4 and max degree8, with two exact coloring implementations. We invoke this source result rather than assuming a larger edge threshold. Its old census is not included in the new replay.

In most cases all unmarks as well as z have P-degree≤3; they can be greedily vertex-colored after any proper 4-coloring of the appropriate ordinary marked induced graph. The following strategy is used on these central marks (and on a slightly enlarged central set when specified). If the central graph is 4-colorable, extend vertex colors to the others greedily, then use the lightest color-pair matching for red, giving at most floor(t/3) red nonlone edges. Otherwise take a vertex-minimal non-4-colorable induced K in the central set. If it is the whole central set, delete a degree-five central vertex w and 4-color the rest, then restore w's star at red cost at most three. If it omits one central vertex v, delete v and a degree-five w in K nonadjacent to v to reach a properly 4-colorable base. Greedily add the other low-degree vertices in the base before using the lightest matching. As v,w are nonadjacent, restore both stars independently using the checked old caps
```
c(2..7)=(1,1,2,3,4,4)
```
and at most three for w. The resulting red count is at most floor((t−d_P(v)−5)/3)+c(d_P(v))+3. A single deletion gives floor((t−5)/3)+3. At most H ordinary marks fail to have degree five, so there are always at least nine genuine degree-five vertices in the central set, and in the one-exterior case the number inside K exceeds the exterior degree bound in the actual branches (at most seven after excluding eight). Thus the nonadjacent choice exists. Every such red count below is ≤160−m, contradicting the minimum augmented red count 161.

### E325, m148, t29

L0=0, so every ordinary α=0, every unmark P-degree=0, and the degree sum of the ordinary marks plus z would be 63−(C+h_z)=63−H. It must equal 2t=58, forcing H=5. This case is impossible.

### E326, m148, t30

L0=0 again forces every unmark P-degree zero, and z has degree ≤3. In the ordinary 12-mark core, a K of order11 omits one ordinary mark v and z is outside. The sum of the two omitted degrees is at least 8−H≥5, since d_P(v)=5−β(v) and d_P(z)=3−h_z. Hence they remove at least four edges, leaving K with at most26, impossible. Order 12 uses one deletion and ≤11 red. The properly 4-colorable case is immediate.

### E326, m147, t32

L0=2 gives U0≤2. Q0=2 and Q-deficit at z≥1 give C≤1, h_z≤1, hence ordinary P-degrees at least four, and d_P(z)≥2. If K has order 11, its outside ordinary vertex v cannot have degree≥5, since v and z then remove at least 5+2−1=6 edges, leaving ≤26. So d_P(v)=4 and the two-deletion red bound is 12. Order12 uses one deletion and ≤12 red. Both meet 160−147=13. Every h_z configuration is covered by h_z≤1 here.

### E325, m147, t31

L0=2 means U0≤2, and z always has degree ≤3. Ordinary P-degrees range from two through seven, by H≤3 and A≤L0=2. For K of order11 there is one exterior ordinary v, and the above two-deletion red bound is at most 13 for each degree 2,…,7. For K of order12 one deletion suffices. Both meet 160−147=13; no stricter constraint on h_z is assumed.

### E325, m146, t33

Q0=2 entails C+h_z≤1, so ordinary degrees at least four and z degree at least two. L0=4, so U0≤4. If each unmark has P-degree at most three, use the ordinary 12-mark central set. In an order11 K, its omitted ordinary v cannot have degree eight: the removal of v and z loses at least 8+2−1=9 edges and leaves at most24, below 27. For d_P(v)=4,…,7 use two deletions, red at most14; order12 one deletion also meets 160−146=14.

If one unmark y has P-degree four, all other unmark P-degrees are zero. Equality U0=L0=4 forces A=0 and Q0−1−h_z−C=0, hence C+h_z=1 exactly. Use the **13** central vertices consisting of the 12 ordinary marks and y (z still greedily colorable). Their degrees are four or five. An order11 K omits two central vertices, and z is also outside. The degree sum of these three omitted vertices is at least 4+4+2=10, with at most three mutual edges, so deleting them loses ≥7 edges and leaves at most26. For order12 only one exterior central vertex remains, of degree four or five, and two deletions give ≤13 red. For order13 one deletion gives ≤12 red. They meet 160−146=14. This completes the full pseudo-mark theorem.

## Use in the support-34 frontier

When a separately proved legal 22-erasure cut leaves exactly twelve F-active vertices, one can additionally keep a residual nonactive z as above (and take a 40-set containing the marks). Ambient-lone degree here is measured within the actual chosen subgraph; removal can only drop it. The theorem proves a valid criterion for success, not existence of z. As a different criterion, if a valid 22-erasure three-anchor cut at F-support 34 uses any anchor with an ambient neighbor outside support, that neighbor is erased, since all retained slots are F-neighbor wings. Then at least 13 actives survive and the ordinary R40 theorem applies directly. A universal selection of such a cut is not established.

## Replay

`sha256sum -c SOURCE.sha256 && node ledger.js && lean -j1 Ledger.lean`. The ledger exhausts feasible raw (E,m,h_z,A,C) choices under the displayed cap inequalities and checks every finite degree bound used for star restoration. The published star masks and archived critical census are separate source dependencies. Lean verifies scalar arithmetic only and does not replay the graph reduction. No whole order-62 or H=13 claim.
