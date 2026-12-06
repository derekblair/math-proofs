# Unconditional 25-unavoidability for order-14 opposite degree at least four

**Theorem.** Every oriented tree of order 14 admitting an incident leaf whose parent has at least four neighbors opposite to the leaf edge's orientation embeds into every tournament on 25 vertices. There are 269,381 such classes up to oriented isomorphism and global reversal, excluding all classes whose maximum eligible degree is at most three. This is not a theorem about every order-14 tree, or a smaller-order conjecture. It has a written reduction and exact finite verification, not a Lean proof.

The previously certified 54,032 classes with maximum degree at least five are disjoint from the 215,349 new strict-maximum-four classes. BASELINE.md gives the exact roster and baseline histogram for the new classes. PRIOR.md and CORE.md describe the inherited directed-spine and connected-core certificate and all branch bounds; no Mat or unverified theorem is assumed. The branch recursion is extended from eight to nine, still using strictly smaller components and the same primary upper bounds.

## Exact new certificate counts

The 215,349 strict-four classes admit the following disjoint proofs of the 25-host bound:

| Certificate route | Count |
|---|---:|
| Directed-path upper bound at most 25 | 208,893 |
| Fixed connected core and central block order at most six | 6,451 |
| Fixed connected core with central block order seven | 2 |
| Pattern-dependent core with improved feedback bound | 2 |
| Direct Hall windmill bound at 24 | 1 |
| Total | 215,349 |

The ordinary six-block checker also supplies 26-host proofs of four of the five leftovers at 25; the fifth already has a directed-path certificate at 26. Those five are not counterexamples, and four are now certified at 25 by the more flexible exact atlas. The last is directly embedded at 24 as shown in WINDMILLS.md.

## Pattern-dependent core and exact central feedback subtraction

Fix h,L,R with h+L+R=25, independent of the host. Choose a global median order and its fixed central interval of order h; its induced ordered pattern D is itself a maximum-forward order. For **each** admissible D, allow an independently chosen connected core K of A and injection into this same interval. This gives a finite portfolio of possible cores, not simultaneous embeddings. For each selected K, component directions are determined by its unique attachment edge and only actual exterior branch images are committed, just as in CORE.md. This stronger quantifier is valid because the entire A can be embedded using whichever choice works on the **observed** central pattern, with outer widths already fixed. Nothing assumes that different choices of K have compatible injections.

For a branch at offset d from the relevant block boundary, let c be the exact number of suitable neighbors of its core image among those d **intervening central positions**, as read from D. The local feedback interval containing the whole exterior side and these d central positions has at least ceil((W+d)/2) suitable neighbors. Precisely c of these are central, so exterior supply is at least ceil((W+d)/2)−c, including when some central positions are unused. If P exterior vertices have been consumed, guaranteeing u unused gives W≥2(P+u+c)−1−d. For a branch of order n_C this is completion expression 2S+t−1 with t=2(u−n_C)+2c−d. Hence the same sorted-tail schedule applies. In these median central patterns 2c−d≥0 by feedback on the central interval alone; and c≤d, so this cannot be worse than the pessimistic subtraction of d in CORE.md. It is not permitted to charge only the occupied central vertices: c counts all correctly oriented intervening positions. No change is made to the unavoidability of the branches.

The improved route independently verifies every model in its exact roster: the first has h=6, L=0, R=19 and uses one of three connected cores, the second h=4, L=4, R=17 and one of two. The independent checker compares model words and checks literal injections, component partitions and integer completion deadlines, using actual neighbor counts independently of the search's sorted-tail arithmetic. The fixed seven-block cases instead use the original pessimistic boundary rule, and match all 1,343 maximum-forward ordered tournament patterns. This exact seven-pattern generator is independently reproduced by treating every possible vertex permutation as a bitwise inversion mask on pair orientations and literally comparing its score with the identity's score.

PRUNING.md proves the interval-matching test used to reject impossible fixed splits before the ordinary arc search, and the unlimited duplicate-pendant transfer and exact finite truncation result for singleton-only branch loads. The refined receipt finder does not use the potentially too-strong ordinary offset intervals. It can discard equivalent marked cores by canonical codes preserving both directions and selected vertices, since all ensuing branch components and orientation constraints are isomorphic.

## Reproduction

Run `node core-check.js` for the full census and the h≤6 checks, and `node last-five.js` for the explicit five remaining keys and their proofs. The first checker requires its exact five unresolved-at-25 keys to match the latter input roster. Selected h≤6 receipts pass 62,207 independent model/tree checks (including the four 26-host proofs); the five-case sidecar checks 2,798 more model/tree pairs plus the literal windmill shape and finite arithmetic controls for its general Hall argument. No random host enumeration is used as a certificate. Logs record each exact output under Node v24.22.3. The inherited d≥5 closed result is separately checkable; its archive SHA-256 is recorded in DEPS.md.
