# A sole low edge among the four degree-nine exceptions is impossible

Let G be K4-free on 62 vertices with ambient maximum degree at most 12 and no free 13-set (no ambient triangle or ambient-lone edge inside the set). Suppose a selected edge-minimal triangle-Ramsey core F has support 29 and four vertices E of F-degree nine; the other active vertices have F-degree eight. Then F[E] cannot consist of one edge of F-triangle codegree two. Extra ambient edges on E do not change the statement. This excludes only the unique-edge/low status in roster (1,1,1,1), not other statuses, the full roster, order 62, or Erdős #151.

We use the pinned [support-29 local sieve](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), the general 13−d protected-wing bound with keep-three extension from the [corrected independent-triple packet](https://github.com/derekblair/math-proofs/blob/06da7bf0db680fe1db79d1926e97fb817ece89e1/research/erdos151-support29-independent-three/PROOF.md), and [Seymour](https://doi.org/10.1093/qmath/25.1.303), giving H≥L and H≡L mod 3 in this setting. The definitions and relevant local facts are as in the [pinned independent-quartet packet](https://github.com/derekblair/math-proofs/blob/d325f69190a0a829c3d65ba3e937ffcd2a0364f6/research/erdos151-support29-independent-four/PROOF.md); the source regenerates the same 7 ordinary and 46 protected degree-nine links. We do not assume the former independent-exception restrictions on the recipients.

## Groups, exits, and ledger

Call the sole exceptional F-edge AB, the other exceptions C,D, and use low/mid/high for F-triangle codegrees 2/3/4. Let P,Q,R count ordinary high-bearing vertices with two, one, or no exceptional high parents. The ordinary local atlas gives precisely two high slots, independent, whose neighbor sets cover the other six. Their common two slots are the two sent bridges, each an incident low edge whose witnesses are the high parents. A P group is specified by its unordered pair of high parents, which cannot be AB. A P vertex sees only its parents and exceptions adjacent to a parent: any additional exception slot would need a high witness. Its only possible third exception is the other endpoint of AB, and only when one parent is A or B.

An edge sent from both ends is a reciprocal bridge. Both its witnesses have two adjacent high slots, and must therefore be exceptions. Reciprocals are exactly F-edges within one P group. A P bridge leaving its group cannot hit an exception because the latter would be a common neighbor of two different exceptions in F[E]. Distinct exits of one group cannot hit the same ordinary receiver (twin low slots would make the receiver a member of the source group).

The earlier group-size argument still works: with p members and D_ij reciprocals in a group, its shared parent-neighbor set has size c≥p+2p−2D_ij. Each parent has at least two exclusive neighbors, so c≤7. The degree-nine high cap gives p≤3, and p=3 gives D_ij≤1 from the degree-nine three-high row bound. This forces c≥7 and D_ij=1, but two adjacent group members need their two exclusive neighbors each on the same side disjoint. Otherwise those two members, their parent, and the shared exclusive neighbor make a K4. At c≥7 there are only two exclusive slots at that parent. Thus p≤2 and reciprocal groups are pairs. Two reciprocal groups cannot share a parent by the degree-nine cap; write d≤2 for the total number. If d=2 they cover E and have groups AC and BD, or AD and BC (the other partition would use AB).

The all-ordinary high graph on Q,R has degree one at Q and two at R. Thus Q is even, and if Q=0 any positive R is at least four (2-regular and triangle-free). With H high edges, L low, and B_s sent bridge edges counted distinctly, the ledger is
~~~
H=2P+3Q/2+R, B_s=2(P+Q+R)−d,
L≥B_s+1,  H≥L,  H−L≡0 mod 3,  2P+Q≤12.
~~~
Here the extra low edge AB is not a bridge (bridges have ordinary origins). Consequently Q/2+R+1≤d, so d≥1 and L=H because H−B_s−1≤1. Aside from AB and the bridges there are s=d−Q/2−R−1 spare lows. The only possibilities are (d,Q,R,s)=(1,0,0,0), (2,0,0,1), (2,2,0,0).

The 2P−2d P-exits have only ordinary receivers and each receiver takes at most one input from any given parent pair. A P receiver can receive at most one P-exit: if it sees just its two parents there is no other visible valid pair, and otherwise its visible exception set is {A,B,t}, t=C or D, and the only possible incoming group distinct from its own is the group with t and the other endpoint of AB.

## No Q

Every P-exit receiver must be incident with at least as many spares as its number b of P inputs. At a P receiver b≤1, and its own two bridges are distinct from the incoming P exit; parity requires a spare when b=1. At a no-high receiver the following rules apply:

* Two P inputs alone are impossible. The ordinary two-low row requires disjoint witness pairs with a perfect cross-matching between them, which needs two distinct exceptional edges.
* Three or more P inputs are impossible. The ordinary no-high vertex has at most four lows, and three distinct P pairs require four witness labels (the literal atlas has no three distinct two-element witnesses on three points). All P slots are mutually nonadjacent. With at most one extra low slot, the low-induced graph has at most one edge because its maximum degree is one. The ordinary four-low row therefore has zero edges among the lows. Its four mid slots must be all four exceptions, and induce two edges, contradicting the sole edge AB.

For the surviving b=1 or 2, ordinary parity requires b+s_x even, where s_x counts incident spares. When b=2 the first rule rules out s_x=0, so b≤s_x holds. Summing gives 2P−2d≤2s. For d=1, P≥2 and s=0; for d=2, P≥4 and s=1. Both contradict this bound.

## Two Q and no spare except the exceptional AB edge

Here d=2, R=0 and P is 4 or 5. The two ordinary Q vertices are high mates, with distinct exceptional high labels: equality would make adjacent high slots at each Q. A Q of label e can send a bridge to an exception f only if e–f is an F-edge, and f cannot be the exceptional high label of its mate. Indeed the latter would give at the mate adjacent high slots f and the source. Thus any exceptional recipient is A or B, from a source labeled at the opposite end of AB.

If P=5, the cap 2P+Q=12 fills all exceptional high capacities, so all have exactly three highs. Their low degrees must then be even (at an exceptional degree-nine vertex, low and high parity sum to one). But AB gives one low each to A,B. The only possible further exceptional lows come from Q bridges, and both endpoints would need one. The two Q labels would have to be A,B, which prevents hits to either by the mate-label restriction. Hence P≠5.

For P=4 the only P groups are the two reciprocals, say AC and BD after swapping C,D if needed. Both C,D have low degree zero (no spare and no exceptional Q hit there), so each must have odd high degree. Each already has two P highs, hence the Q labels are C,D. The ordinary P exits cannot land on P of the other group, since a P sees at most three exceptions and these two parent pairs are disjoint.

A Q receiver would need two P inputs by ordinary parity, because its mate-edge is high and its own two low bridges are distinct from the inputs. Its four-low/high row would need a high witness for each nonbridge slot, with disjoint witness pairs. Both P witness pairs are exceptional, and there is only one exceptional high there, impossible.

At a no-high receiver of one P input, exactly one Q hit is needed, since the only other possible ordinary hits are the two Q. The no-high two-low row needs disjoint witness pairs and cross-matching. The Q label C or D has no exceptional edge and so cannot match either P label. At a no-high receiver of two P inputs, both reciprocal groups are involved, so all exceptions are visible. Its Q hits then come in pairs: one hit supplies its origin and mate as neighbors, and the mate's label is also visible. Zero hits is ruled out by the two-P matching requirement. Two hits leave exactly one edge among the four low slots, the Q mate edge, because both P lows have only exceptional witnesses and all low slots here are ordinary. This violates the four-low atlas. None can receive the P exits, contradiction.

This closes the single low exceptional edge. The finite replay verifies the necessary local and integer/parity receipts; the global receiver arguments above are written. No Lean claim.
