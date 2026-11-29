# At most eight subplanes in a 40-point order-12 arc core

## Scope

Let K be a Steiner 2-(40,4,1) design. Call any closed 13-point subdesign a *subplane*; its induced blocks form a plane of order three. Let F be a **selected** family of subplanes such that no ambient line belongs to three of its members. Then |F| ≤ 10. The bound is sharp for selected families; moreover, any such family of 9 or 10 forces K to be PG(3,3). Consequently, if the no-three condition holds for **all** subplanes of K, then K has at most **eight** subplanes. This final upper bound is sharp for abstract Steiner designs as witnessed by the included 130-line fixture. No sharpness claim is made for actual order-12 arcs.

For a hypothetical projective plane of order 12 containing a subplane of order 3, Tomar's maximal 40-point arc gives precisely such K, and Tomar's theorem establishes the no-three condition among **all** its subplanes. This improves the numerical upper bound in that theorem from 14 to 8, conditional on the same underlying no-three theorem. It does not rule out the order-12 plane or establish that any such arc exists.

The proofs below are combinatorial, with independently reproducible finite local classifications. The Lean files check the projective ten-cap and the arithmetic profile consequences; the universal incidence argument as written in this document is not formalized end-to-end in Lean.

## Incidence identities

Every point of K lies on (40−1)/3 = 13 lines. Let P be a subplane and x outside P. The lines from x to the 13 points of P are distinct, since a line through two points of P stays in P. Hence every line through x meets P. Thus an ambient line meets each subplane in one or four points, the latter exactly when the line is contained in the subplane.

Any two distinct subplanes meet in exactly a line: their intersection meets every line of either and is closed under joining pairs. In a plane of order three, a proper closed subset meeting every line must be a line. Indeed, if it contains a line and a point off it, the four joins from that point to the line cover the plane. If it has no line, closure makes its size at most one, which cannot meet all thirteen lines.

Write n = |F|, and rp for the number of family members containing point p. An ambient line contained in t members satisfies
**The sum of r(p) over p on L is n + 3t.**
A *matched* line of a family member is one shared with another family member. Each member has exactly n−1 matched lines, all distinct by the no-three condition, so n ≤ 14. For each plane through p, exactly (rp-1) of its four lines through p are matched, leaving (5-rp) unmatched. Thus 0 ≤ r(p) ≤ 5. A point of depth at least three is determined by its set of containing family members: two points with the same such set would have their joining line in at least three members.

## No selected family of size 11 through 14

- **14.** Every line of each member is matched, so each used point has depth five. The total memberships 14×13 = 182 cannot be divisible by five.
- **13.** Each member has one unmatched line, and every used point is depth four or five. All points of its unmatched line are depth four, and those are precisely its depth-four points. The 13 distinct unmatched lines have 52 point-line incidences, each depth-four point being on four such lines. Thus there are 13 depth-four points. The unmatched lines contain 13×6 = 78 distinct pairs, so the 13 points make a new subplane. Its intersection with each old subplane is the latter's unmatched line, and all these intersections are distinct. The enlarged family would still satisfy no-three, contradicting 14.
- **12.** Each member has two unmatched lines, meeting in its one depth-three point; their six other points have depth four, and its six remaining points depth five. The total depth-five memberships would be 12×6 = 72, impossible.
- **11.** Three unmatched lines can be concurrent or form a triangle. The respective multiplicity profiles per plane at depths (2,3,4,5) are (1,0,9,3) and (0,3,6,4). With t concurrent members, the depth-two, four, and five counts require 2 divides t, 4 divides 66+3t, and 5 divides 44−t. The first two imply t is 2, 6, or 10, and none satisfies the third.

## Ten members force the PG(3,3) ambient

For four unmatched lines in a projective plane of order three, the types are all concurrent, exactly three concurrent, and no three concurrent. At depths 1 through 5 they have profiles
- A = (1,0,0,12,0)
- B = (0,1,3,7,2)
- C = (0,0,6,4,3)
With type counts (a,b,c), weighted membership totals at depth k must be divisible by k. Exactly four possibilities remain:

| (a,b,c) | Total point counts at depths (0,1,2,3,4,5) |
| --- | --- |
| (10,0,0) | (0,10,0,0,30,0) |
| (5,0,5) | (2,5,0,10,20,3) |
| (0,0,10) | (4,0,0,20,10,6) |
| (2,4,4) | (3,2,2,12,17,4) |

In the second row, all five type-C planes must contain all three global depth-five points; the line through a pair is then in five planes. For either of the last two rows, any line through two zero points is external and its remaining two points both have depth five (its weight is ten). In the third row, the three zero-pair lines through each zero point exhaust the six depth-five points. For any fixed depth-five point, the lines of this type through it therefore pair all four zero points into two pairs. On each such line the other depth-five point must have the complementary five-member label, as the two labels are disjoint on an external line. That point is unique, so two distinct lines contain the same pair of depth-five points, a contradiction. In the last row, two zero-pair lines through each zero point exhaust four depth-five points; for any depth-five point this would pair all three zero points, impossible.

In the remaining row there are ten private centers of depth one, one per member, and 30 other points of depth four. Label the latter by their four containing members. Any two distinct labels meet in at most two members. Thus their triples are distinct, and the thirty 4-labels use 30×4 = 120 triples. They form a Steiner quadruple system SQS(10).

This SQS forces the whole ambient:
1. A matched line is exactly the four label points whose 4-labels contain its prescribed pair of members.
2. A member's unmatched lines are its private center plus triples of label points. Fixing this member in the SQS and deleting it from each of its 12 labels gives an STS(9) on the nine other members. The three 3-labels of an unmatched line are a parallel class in it: intersections of two are impossible on a line contained in only one member. The STS(9) has a unique parallel resolution, so its four unmatched lines are forced.
3. An external line has weight ten and point depths only one or four, so consists of two centers and two 4-label points. The four membership sets on it are pairwise disjoint, hence the center labels are the two members complementary to the two disjoint 4-labels. Conversely any pair of disjoint labels lies on an external line. All such lines are forced.

There is one SQS(10) up to isomorphism. For a self-contained finite check, fix a point of any SQS, normalize its derived STS(9) to the affine plane of order three, and cover its 72 unused triples by the 54 admissible fours. There are exactly three anchored completions and they form one orbit under the 432 affine relabellings; see `sqs.py` for all exact checks, including the independent labelled STS(9) census. This agrees with the classical uniqueness attributed to Barrau.

The space PG(3,3) has a selected family of ten subplanes given by the dual planes to the ten projective zeros of x₀x₁ + x₂² + x₃², a ten-cap. The finite fixture checks no three selected planes contain the same line, and point depths are ten ones and thirty fours. Thus the unique forced ambient above is PG(3,3), proving sharpness for selected families. Its **full** plane family violates no-three, since four planes contain each line.

## Nine members extend to ten

At nine members the five unmatched lines of each member have one of the following local profiles at depths 1 through 5:
- A = (0,2,4,6,1)
- B = (0,1,7,3,2)
- C = (1,0,4,8,0)
For a symbolic check, dualize the five unmatched lines to five marked points. If four are collinear, the fifth is off that line and the result is type \(C\). Otherwise let \(N_j\) count dual lines with exactly \(j\) marks. The incidence and pair counts give \(N_2=10-3N_3,\ N_1=3N_3,\ N_0=3-N_3\). Three 3-marked lines would cover at least six distinct marked points, so \(N_3\le2\). Zero is impossible: then each marked point uses all four through-lines for secants to its four peers, leaving no line with a single mark, whereas from an outside point the total five marks cannot sum from even occupancies. This gives types \(A,B\) for \(N_3=2,1\), respectively. The finite local checker also evaluates every five-line subset of PG(2,3). Types (A,B,C) occur 702, 468, and 117 times. In type (C), four of the unmatched lines each have one depth-three point, while the fifth, called the roof, consists of all four depth-three points; each of the eight matched lines has one depth-three point.

As above, membership divisibility gives only four profiles:

| (a,b,c) | Total point counts at depths (0,1,2,3,4,5) |
| --- | --- |
| (0,0,9) | (1,9,0,12,18,0) |
| (1,2,6) | (2,6,2,14,15,1) |
| (2,4,3) | (3,3,4,16,12,2) |
| (3,6,0) | (4,0,6,18,9,3) |

Each line through two zero points has weight nine and therefore its other points consist of one depth-four and one depth-five point. Three zero points cannot lie on a line, and each such depth-five point can occur in at most one zero-pair line: the depth-four partner has the unique complementary four-member label, so determines the line with it. This gives C(n₀,2) ≤ n₅, contradicting the last two rows. The second row is impossible because a type-B member needs two depth-five points when only one exists.

For the first row, let u be the unique zero point and let W consist of the twelve depth-three points. Their three-member labels form an STS(9) on the nine members: every pair of members has exactly one such point on its matched line. Consider any pair in W. If their labels meet, they lie on the roof of the one common member, contained in W. If the labels are disjoint their line is external and its remaining two points must have weights summing to three. With weights in {0, 1, 3, 4}, only 0+3 is possible: the line contains u and one more point of W. Every 3-label has disjoint partners in the STS(9), so every pair of u and a point of W is also on such a line. Thus W ∪ {u} is a closed 13-point subplane. It meets each old member in its unmatched roof, yielding ten selected members without creating a three-fold line. The ten-member classification applies.

## Sharpness for the global abstract bound

The literal 130-line design in `sharp8.json` has exactly eight subplanes, and at most two contain each line. To reproduce independently, `sharp8.py` verifies unique ambient joins and considers every line with each of its 36 off-line points. If a subplane contains such a line and point, the four joining lines are distinct and span its 13 points; conversely the span is accepted only when closed under every pair join. This 4,680-span census covers every possible ambient subplane. This fixture is not asserted to extend to a plane of order 12.

## Reproduction

```sh
sha256sum -c SHA256SUMS
python3 profiles.py
python3 sqs.py
python3 sharp8.py
python3 verify_sharp_eight.py
python3 mklean.py   # regenerates the finite labels
lean IncidenceArithmetic.lean
LEAN_PATH=.:$LEAN_PATH lean -o CapData.olean CapData.lean
LEAN_PATH=.:$LEAN_PATH lean CapFinite.lean
```

The finite Lean checks use Lean 4.27.0 and matching Mathlib. The written incidence proof handles symbolic membership and extension; ordinary kernel `decide` checks the arithmetic profile lists and elliptic fixture. The Python enumeration is a separate implementation with no external solver or runtime dependency.

## Sources

- T. S. Tomar, *Subplanes of order 3 and maximal arcs in projective planes of order 12*, [v1](https://hexagonmath.org/2611.00389v1), Theorem A and §7, especially Lemmas 7.2–7.4 and Theorem 7.6; [author's PDF](https://www.mefyi.com/papers/projective-plane-12-subplanes/projective-plane-12-subplanes.pdf). The no-three result for the order-12 arc is imported; the numerical strengthening and ambient classification are the conclusions here. No absolute priority claim is made.
- R. Brier and D. Bryant, [*On the Steiner Quadruple System with Ten Points*](https://bica.the-ica.org/Volumes/91/Reprints/BICA2020-20-Reprint.pdf), Bulletin of the ICA 91 (2021), 115–127. Their introduction attributes SQS(10) uniqueness to Barrau; this packet also supplies a direct small finite check.
