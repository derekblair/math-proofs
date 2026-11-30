# Nine unmarked vertices, one quotient triangle and zero or two quotient squares

**Theorem.** Every finite connected simple cubic graph with a polyhedral cellular embedding in the projective plane with exactly nine vertices outside its facial triangles contains a simple cycle of length 4, 8 or 16 if its facial-triangle quotient has exactly one facial triangle and either zero or two quadrilateral faces. This leaves the one-triangle one-square case and all zero-triangle cases untouched.

Use the [contraction and lift lemma](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md) and suppose no target cycle exists. In the simple cubic polyhedral quotient a simple cycle of length d with j unmarked vertices lifts through the interval [2d−j,3d−2j]; write (d,j). The unique triangular face has one U (call it X) and two marked vertices. The other eight U are free. The possibility of an all-U triangular face is excluded because it would already have been contracted.

Two faces meeting at a vertex share precisely one edge, since each pair of sectors at a cubic vertex shares an intervening edge and polyhedrality prohibits any further intersections. These two closed face disks have a disk union with simple boundary, keeping every vertex and losing two edges from the degree sum. At a cubic corner the three incident closed disks meet pairwise on the three corner edges; their union has a simple boundary of degree sum minus six, losing just the common corner vertex. Attaching two disjoint face disks along separate edges to a third has simple boundary of degree sum minus four and keeps all vertices. A pair of vertices lies on at most two faces; if it lies on two, their shared edge joins that pair. These statements apply regardless of orientability.

Write Q,P,B,S,R for the face counts from degree four through eight, and m for the number of long faces with degree at least nine, E for their total excess over nine, and C=6m+4E. Let I,a,b count triangle–pentagon, pentagon–pentagon and pentagon–hexagon edges. Euler and incidence at pentagons imply
```
P = 3 − 2Q + S + 2R + 3m + E,
C ≤ −15 + I + 14Q + 2S − 2R + 2a + b.
```
For the latter count the five edges per pentagon and use at most 4Q square ends, 7S heptagon ends, 8R octagon ends and 9m+E long ends. Also the bipartite subgraph of the simple dual from its triangle/pentagon side to other faces has 3+5P−2(I+a) edges; the sphere double cover gives e≤2v−2. Thus
```
7m + 3E ≤ −12 + 8Q + 2B − S − 4R + 2I + 2a.     (D)
```

## Local face restrictions and one necessary long incidence

Label a face by degree type and U count. Short palettes are Q3, P0/P1/P4/P5, B2/B3/B6, H3/H4/H5/H7, and R5/R6/R7. Square faces avoid the triangle and X by (5,3) and the square's single mark. Squares are U-disjoint and face-disjoint by (6,4/5), so Q≤2. No pentagon contains X by (6,1/4/5). Heavy P4/P5 do not meet the triangle even at its MM edge, by (6,5) or the absence of marks. A pentagon at the triangle therefore has one free U and uses its unique MM edge, so I≤1. A light P0/P1 never meets another pentagon (its merged octagon needs at least five U, incompatible with the shared edge of the prospectively heavy other face); nor does it meet any hexagon (by (9,2/3/4) for B2/B3, and B6 only has UU edges). The heavy faces P4/P5 use only free U.

B2 and B6 avoid X by (7,2/6). A B3 at X is an *anchor*. Distinct B3 are U-disjoint by (10,4/5); a B2 and B3 cannot share exactly one U by (10,4). Any B2 at U is disjoint from heavy pentagons: P4 would give (9,4/5) and P5's UU edge would give (9,5). A B3 meets P4 only at an MU edge with one common U, since overlap two would give (9,5) and P4 has no MM edge. It meets P5 only at a UU edge. At most one B6 exists (two would share at least four U), and at most three B3 exist (they are disjoint on the nine U). Every hexagon uses at least two free U.

H3/H4 avoid X by (8,3/4); H7 avoids X because no marked partner for a triangle edge is available. Every H uses at least three free U, and H5 at X uses four. Any H5 and B3 touching U give (11,6/7) or exceed the intersection bound. R5 avoids X by (9,5); each R uses at least five free U. A 9-face containing X can only have one or eight U. Indeed its initial palette is 0,1,6,7,8,9; attaching the triangle excludes 6/7, and 9 cannot contain the marked partner at X. It is impossible in the presence of any heavy pentagon, where it shares at least three free U.

At least one external face at X is long. The only short possibilities there are B3,H5,R6,R7. If both external faces were short, they and T would meet at the cubic corner X, giving degree d1+d2−3 and U count j1+j2−2−s, where s is 1 if the endpoint beyond X of their shared edge is U. For B3 paired with B3,H5,R6,R7 this gives (9,3/4), (10,5/6), (11,6/7), (11,7/8). H5 paired with H5,R6 gives (11,7/8), (12,8/9). All hit targets. Any remaining pair has combined U at least twelve, hence impossible face intersection on nine U. This proves m≥1.

## Zero squares

If all P are light then a=b=0 and S≤8 by the 24 free incidence slots. The C bound gives C≤−14+2S≤2, contrary to m≥1.

Let h count heavy pentagons. The slot bound is 2B+3S+5R+4h4+5h5≤24, where h4,h5 are counts by U type. Combined with (D) it gives
```
7m+3E ≤ 14 −4h4−5h5 +2a−4S−9R.   (D0)
```
The 14 incorporates I≤1.

### Only P4

At any mark, three P4 are impossible: they would share their three distinct corner edges, each with one U, and thus use nine distinct free U in their union. Consequently their MU adjacency graph (which requires a shared mark) is a matching. Also each P4 has three UU and two MU edges, so a_UU≤floor(3h/2), a_MU≤floor(h/2). If two P4 share any U, then they share an edge, which is UU exactly when they share two U. They cannot meet without U since they have only one mark each.

- If 1≤h≤3 then (D0), even with 2a≤h(h−1), gives S=R=0. There are at most three B3 and one B6, and B2 cannot contact P4, so b≤4h. Thus C≤−14+h(h−1)+4h<6.
- If h=4, (D0) similarly gives S=R=0. Now (D) and m≥1 give B+I+a≥10, hence B≥3. No B6 is possible, since six of eight remaining free slots would then be used and B≤2. Each P4 contact with B3 uses one of two MU edges, so b≤8. The inequality C≥6 requires a=6, I=1 and b=8. Every P4 therefore has two B3 neighbors at its marked corner. These are distinct (faces have at most one shared edge). They share no U with each other, and share one U each with the P4. Their three-face corner boundary is (11,8), a contradiction.
- If h=5, let D' be the sum of U intersection sizes over the ten unordered P4 pairs. Free occupancy counts totaling 20 in eight vertices, each with capacity three, give D'∈{16,17,18,19}. Since a_UU=D'−a≤7, a_MU=2a−D'≤2, and a≤10, the only option is D'=16,a=9. The free occupancy is then four multiplicities two and four three, so I=0. Any additional face at a free U uses one of the four vacancies. B2 is forbidden there, and at most one B3 fits, since two would require at least five free vacancies (only one may be at X). R is impossible. If H5 supplies the short incidence at X it exhausts the four free vacancies, and with B=0, S≥1 the right side of (D) is at most five. Otherwise a B3 supplies that incidence, which requires two free vacancies and leaves too few for H. Thus the right side of (D) is at most eight, so the long face is a 9-face. It contains X, and cannot have eight U due to heavy overlap; thus no free U. The remaining two free vacancies still need incidences but no eligible face can supply them: no further heavy/B/R/H face or long face, and light P cannot meet heavy P.
- If h=6 the 24 free slots are all saturated at three, so D'=24. From a_UU≤9 and a≤15 we must have a=15. But a_MU=30−24=6 exceeds three. Greater h exceeds the free slot bound.

### One P5

Two P5 share at least two U, and if exactly two their combined boundary is (8,8), so at most one. Write t for the number of P4. Each P4 must use exactly two U of P5: positive overlap is forced by the eight free U, and the shared edge on P5 is UU. Thus each uses a pair from the three outside free U, at most t=4 by slot capacity. Any two of these outside pairs meet, so all the heavy faces are pairwise adjacent, with a=binom(t+1,2).

For t=1,2 the slot bound gives B≤7,5 respectively, and (D) gives 7m+3E≤6. For t=3 the three outside pairs cover all three outside U; if they were the same pair, their P5 portions would be three disjoint pairs in five vertices, impossible. Thus I=0 and with B≤3 the bound is again at most six. For t=0, B≤9 gives from (D) that S≤1,R=0 when m≥1; then the C bound and b≤5 (P5 has only five edges) give C≤−7.

For t=4 the four square-free P4 contacts on P5 are four distinct edges of its 5-cycle. Exactly two free vacancies on P5 remain, at the endpoints of the omitted edge; all other P5 U lie on two P4 as well. The outside incidence multiplicities are 3,3,2. This gives one outside vacancy and no uncovered free vertex, hence I=0. Only an anchor B3 can supply a short incidence at X: H5 uses four free U, R uses at least five, neither fits three vacancies. The anchor needs two free U and can only meet P5 on a UU edge. Since there is just one vacancy outside P5, it must take both P5 endpoint vacancies and share their edge. Then B=1, S=R=0, and the outside vacancy must lie on a long face (light P excluded; no other heavy/B/H/R incidence available). Equation (D) gives m=1. The long face contains X and a free U, so has degree at least ten by heavy overlap. But the anchor only has up to three heavy contacts: the P5 and the P4 incident at each of its two free U (a P4 contact needs U and cannot be at X). Thus b≤3 and C≤−15+20+3=8, not the required ten.

## Two squares

Let O be the two free U outside the two disjoint square triples. A B2 avoids both squares ((8,j≤4)); a free B3 uses at most one U on each; an anchor B3 must avoid both, as if it touched a square the square and T attach disjointly to it, giving (9,5). Thus an anchor uses O. A B6 needs O and two U on each square. If it exists, it excludes B2 and an anchor on O by (10,6/7), and any free B3 meeting it would need exactly one shared U (two gives (10,7)). The B3 must then take the omitted U of each square, so at most one such B3 exists. Without B6 any B2 uses O, and any free B3 uses at least one O and they are mutually disjoint. If a B2 coexists with B3, the B3 must use both O (otherwise (10,4)), and at most two faces contain O. This proves B≤2 in all cases.

An H5 at X avoids both squares: otherwise it and the square and T give (10,6/7). It cannot find four free U outside them; no H can contain X. R5 is free and must avoid both squares by (10,6/7). R6 has at most one U per square, and cannot find enough in those plus the three outside U (including X). An R7 must use exactly two from each square and all three outside U to reach seven. Attaching the two disjoint squares gives (12,9), forbidden. So R=0.

A P5 must avoid both squares ((7,6) on meeting), so is impossible. Each P4 uses either two U from each square (double) or two from one square and O (single). Indeed sharing exactly one square U would give (7,6). Each square contact uses one of its two UU edges, and at most two single types can occur since they all use O. Thus h4≤3.

If h4=3, there is precisely one double and one single on each square (two singles on the same square plus the double would need three UU edges there). The two P4 touching each square occupy its two different UU edges, so the P4 union covers every free U and I=0. Also B=0. Indeed B2 on O cannot meet the single P4, an anchor on O shares two U with it, and B6 meets it in at least three. A free B3 would have to use precisely one O and one U of each square, since two O would already give two U on a single P4. Its square U must be the U omitted by that square's single P4, and both omitted vertices are on the double P4, again an impossible two-U intersection. Then (D) gives 7m+3E≤10. If h4≤2, a≤1 and B≤2 give 7m+3E≤12. Hence m=1 in either case, and since no H/R supplies X the short external face at X is an anchor B3 on O.

That anchor excludes single P4, H5 and B6: single P4 intersects it in both O, H5 cannot use either O and would thus share ≥3 U with some square, and B6 was already handled. The remaining P4 are double. If at most one occurs, at least one UU edge from each square lacks a short neighbor (only P4 or H5 could cover such an edge), so both those edges must touch the sole long face. The dual bound with a=0 gives 7m+3E≤10, so it has degree nine or ten and contains X and at least four square U. By polyhedrality it has at most two U from each square, plus O and X, so at most seven U. At d=9 with X, the only options are one or eight. At d=10 the palette through seven is 0,1,2,3. Neither permits at least five U.

If two double P4 occur, their contacts with each square are its two different UU edges. They share exactly the two middle U of these pairs, one from each square, and the edge joining those vertices. Glue the two P4 disks along that edge, then the two disjoint square disks along their respective two-consecutive-edge boundary paths in the glued disk. Each attachment is an interval in that boundary, and polyhedrality forbids any other intersection: each square shared exactly its one prescribed edge with each P4. The resulting disk has boundary length 5+5+4+4−2·5=8. It loses only the two middle U of the square UU paths, hence has four U. This is (8,4), a contradiction.

These arguments exhaust Q=0,2 at T=1. They do not use a census of embeddings or claim Lean formalization.
