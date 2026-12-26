# Strong cliques without a prescribed even cycle

**For approval · [pinned reader note](https://github.com/derekblair/math-proofs/blob/335ac12848b89d4312b9e6ede108da8ab6497860/research/dossiers/even-cycle-strong-clique/NOTE.md) for review.**
At degree six the 13-vertex example gives 23 strong edges against 21,
and [#157](https://github.com/derekblair/math-proofs/pull/157) shows that
23 is the exact maximum. This is the only exception in the survey's
eight-cycle range. For general $k\ge3$ remove the endpoint from the
conjecture and keep the rest a question outside the proved ranges.

[Note](NOTE.md) · [Figure](c8-profile.svg) · [Declaration index](#declaration-index) ·
[Verbatim statements](STATEMENTS.md) · [Search log](SEARCH.md) · [Replay](REPLAY.md)

Checked on 14 December 2026 PST. **NO_MATCH_FOUND_WITHIN_DOCUMENTED_SCOPE**
for an external precedent giving or implying the boundary refutation.
The #171 and #185 constructions coincide. The conjecture, the hairy clique,
the matching statement and the underlying short-cycle mechanism all
have precedents. There is no claim of priority. No correspondence or submission.

## Degree ranges

For finite simple hosts $G$ of maximum degree **at most** $d$, let
$M_k(d)$ be the largest size of an edge set such that every pair meets
or has a joining edge in $G$, with no ordinary $2k$-cycle in $G$.
The joining edge can be unselected and a cycle can have chords.
The `H ≤ G` convention takes precisely the selected edges as a spanning
subgraph. This is the same proximity test as distance at most two in
the line graph. In the latter presentation `C` is a finset of unordered
edges. In particular a degree **cap** in an upper theorem need not be
attained in the host. The boundary witnesses do attain it.

Write $B_k(d)=(2k-1)(d-k+1)$ and
$f(k)=4k-2$ for $3\le k\le9$, $\lfloor22k/5\rfloor-4$ for $k\ge10$.

| k | Counterexample at d = 2k−2 | General cutoff | Best certified equality with B in the repaired range | Repaired caps left open here |
|---|---|---|---|---|
| 3 | 11 > 10 | 10 | d ≥ 5 (draft #177), d ≥ 7 on master via #214 | none using #177 |
| 4 | 23 > 21, exact | 14 | d ≥ 7 (#157) | none |
| 5 | 39 > 36 | 18 | d ≥ 18 | 9–17 |
| 6 | 59 > 55 | 22 | d ≥ 22 | 11–21 |
| 7 | 83 > 78 | 26 | d ≥ 26 | 13–25 |
| 8 | 111 > 105 | 30 | d ≥ 30 | 15–29 |
| 9 | 143 > 136 | 34 | d ≥ 34 | 17–33 |
| ≥ 10 | excess k−2 | ⌊22k/5⌋−4 | d ≥ f(k) | 2k−1 through ⌊22k/5⌋−5 |

The counterexample column gives witness sizes from T06. Only the $k=4$ row
uses a certified boundary **upper** bound here. In the repaired range,
the precise outstanding interval in these Lean results is
$k\ge5,\ 2k-1\le d\le f(k)-1$. The stronger
[#183 C10 profile](https://github.com/derekblair/math-proofs/blob/8cfc0bcc5ea8529897e077429f709fe88ff1f307/research/dossiers/c10-strong-clique/README.md)
claims equality from nine by a written reduction and exact computation.
Its upper argument has no end-to-end Lean check at that pin. This explains
why the table still includes 9–17. No conclusion about optimal thresholds
follows from the limits of a proof.

**Attainment.** The classical hairy $K_{2k-1}$ has $d-2k+2$ private
leaves per core vertex. The core supplies every needed joining edge.
Only core vertices can lie on cycles. The count is
$\binom{2k-1}{2}+(2k-1)(d-2k+2)=B_k(d)$.
This written construction also works at $d=2k-2$ with zero leaves,
where it loses to the boundary example. [T13](STATEMENTS.md#t13)
formally starts at $2k-1$. Its first declaration concerns one graph.
[T12](STATEMENTS.md#t12) supplies the missing universal upper bound
at $d\ge f(k)$. The witnesses have degree exactly $d$, so equality
also holds for the exact-degree optimization throughout the stated
optimal ranges.

**The eight-cycle theorem.** With $d=0,1,\ldots,6$ in order,
$M_4(d)=0,1,5,10,14,19,23$. For $d\ge7$ it is $7d-21$.
[T01–T05](STATEMENTS.md#t01) give both directions, including the explicit
13-vertex witness. The [preprint](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/preprints/c8-strong-clique/paper.tex)
and [verification record](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/VERIFY-157.md)
are pinned with [Final.lean](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Final.lean#L73).
No uniqueness at small caps or edge-colouring result follows from this profile.

## One boundary family in two coordinate systems

**Count #171 and #185 once.** Here is the isomorphism at
$d=2k-2$, $k\ge3$, using the actual zero-based indices in
[#171, OneChordFamily.Rel](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L103)
and [#185, STRC6.fkAdjOrd](https://github.com/derekblair/math-proofs/blob/9ab489ab73a57509dbcb0bba3cbeef01f373c80a/research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkDisproof.lean).
The #171 draft head `b0e0d7db0f1429928c78d0f0be23f144e1a0ee4a` has the same
construction files as `d07694461fc06a40e417fdf09cc62a88ad5baa9c`.

| #171 vertex | #185 index | image (inclusive) |
|---|---:|---|
| A(0), A(1) | 0, 1 | W |
| B(j), 0 ≤ j < k−1 | 2+j | A = [2,k] |
| A(i), 2 ≤ i < 2k−2 | k−1+i | X = [k+1,3k−4] |
| L(false,p), 0 ≤ p < k−2 | 3k−3+p | [3k−3,4k−6] |
| L(true,p), 0 ≤ p < k−2 | 4k−5+p | [4k−5,5k−8] |

Each row maps bijectively onto its interval. Together they partition
$[0,5k-8]$. The complete A–B incidence in #171 maps onto precisely the
edges between W ∪ X and A in #185. The sole A–A edge maps to 01 and each
leaf maps to a private neighbor of its own hub. Both predicates reject
every other pair. This proves adjacency equivalence in both directions.
The identification concerns the boundary specialization only. #185 also
excludes all longer cycles there. Result D below also compares the earlier family from #148.

The [Lean isomorphism](BoundaryIso.lean) in T08 imports each original
graph definition unchanged under Lean 4.34.1. This extra check is distinct
from the #185 proof on 4.33.1. For comparison #157 numbers the small side
0–2, the hubs 3–4, the rest of the large side 5–8, and leaves 9–12.
At $k=4$ the #185 indices in order become
`3,4,0,1,2,5,6,7,8,9,10,11,12` in #157 (direct inspection).

The one-chord write-up counts $d(k-1)+1+2(d-k)$ edges for $d\ge k$.
At the boundary this is $2k^2-2k-1=B_k(2k-2)+(k-2)$.
The #171 lemma `card_edges` supplies a lower bound, and
`boundary_counterexample` concludes a strict inequality. Use T06 for
the exact count, equality of the selected set with the edge set and
absence of every cycle of length at least $2k$. An odd cycle using the
chord also has at most $k-1$ visits to the small side and hence length
at most $2k-1$.

## Audit of the series note

The input is [#410 at 39c82b5](https://github.com/derekblair/math-proofs/blob/39c82b555d1fc492188e332b6a87308621a2ac1b/preprints/strong-clique-c2k-free-series/SERIES-NOTE.html),
still a draft. Its conclusion about smaller caps needs updating.

### A · General bound and structure

#220 gave $5k-2$ (T16). #226 lowered that to $f(k)$ (T11–T15),
carried to master in #314. Woodall's cycle theorem is a classical
ingredient with its own checked proof (T15). Replace “Sharp for every
Δ ≥ 2k − 1” with the following.

> The hairy clique realizes the proposed value for every d ≥ 2k−1.
> The general upper bound proves optimality for d ≥ f(k). For d ≥ f(k)+1
> equality determines the graph of the selected edges on their endpoints,
> up to isomorphism.

Both structural results need $d\ge f(k)+1$. Stability additionally takes
`[DecidableEq V]` and $|C|\ge B_k(d)-(d-f(k))+1$. It gives a covering
clique of size $2k-1$, at most one core neighbor per outside vertex,
and at most $d-(2k-2)$ selected outside neighbors per core vertex.
The exact natural-number inequality is in [T14](STATEMENTS.md#t14).
Uniqueness takes $|C|=B_k(d)$ and forms `fromEdgeSet C` **before**
inducing on vertices incident to $C$. Thus delete its isolates. The statement determines neither the host $G$
nor the ambient graph induced on the same support. Extra components, isolated vertices and unselected
edges are outside the reconstruction. A disjoint extra edge already
defeats uniqueness of the host. Neither structural result has been
extended to the better numerical cutoffs in the table.

### B · Six-cycles and an independent check of #177

The #410 chain $11\to10\to8\to7$ is correct (T17–T20).
#210 closed unmerged. #281 used the same head
`2f79abfb95f7a100780601615f4a6b6494997117`. #214 merged into
the stacked branch and is present in the #314 tree.

**PASS at draft [#177](https://github.com/derekblair/math-proofs/pull/177)
head `cde0700bbc61b4a6f5a598285bbd78178ca46348`.**
I verified the source manifest, built the standalone `C6Sharp.lean` with
`--trust=0`, imported the result and checked both elaborated types and
axioms. Only Mathlib and Lean are imported. The source contains neither a
SAT import nor an assumed enumeration. Both declarations depend only on
`propext, Classical.choice, Quot.sound`. The independent Python replay
matched the committed log byte for byte. It covers 90 + 225 chart/cap pairs,
308 by paired counts, one by weights and the last six by splitting or
charging. That calculation is corroboration. The Lean proof stands alone.

[T21](STATEMENTS.md#t21) binds the section parameters of the upper bound.
It works for arbitrary finite `V : Type` with decidable equality, a host
$G$, and a selected $H\le G$. The host is capped and $C_6$-free, and
the closeness test permits ambient joining edges. Conversely any finset
of actual strong edges gives such an $H$ by taking precisely those edges.
Thus the presentation changes no extremal problem. The upper theorem takes
**a cap** $d\ge5$ and applies even when the actual degree is lower. The
second theorem constructs equality at each cap. For actual degree four,
applying the first theorem with cap five gives only 15.

| Earlier dossier | Hypothesis in the checked upper implication | Relation to #177 |
|---|---|---|
| #151 · T22 | 34 cuts UNSAT, cap 4, ≤ 11 | Still conditional. Fresh LRAT checks pending per dossier. The 11-edge lower bound is unconditional by T06. The low-cap computation in #177 is outside Lean. |
| #152 · T23 | 180 leaves UNSAT, cap 5, ≤ 15 | Fresh LRAT checks pending per dossier. T21 independently gives 15 and attainment. |
| #217 · T24 | 392 leaves UNSAT, cap 6, ≤ 20 | The dossier records external `cake_lpr` acceptance. T21 independently gives 20 and attainment. |

The conditional declarations retain `hUNSAT`. An axiom list cannot remove
a theorem parameter. The separate lower theorems in T23–T24 require no SAT
premise. Do not describe the entire low-degree C6 profile as Lean-verified.

### C · Eight-cycles

The #410 chain $14\to13\to12\to11$ (T25–T29) is valid, including
the 56-edge example at eleven. The separate #269 draft (T32) reports a
result specifically at cap ten. Its
[rebuild report](https://github.com/derekblair/math-proofs/blob/6aaa8362938ce9fbd4c2410632aff8c89512b166/research/dossiers/strong-clique-c8-free-delta10-k4-wip/README.md)
is historical evidence only here. #157 supersedes all these bounds.
Use T01 for caps 7, 8, 9 and 10 as well. The exact profile in #157 and
the draft in #177 use matching supports independently of the earlier stack.

### D · Boundary

T06–T10 give the dependency map. The earlier $G_k$ of #148 gives
$B_k(2k-2)+1$ on $4k-4$ vertices. Its Mathlib bridge specifies a size
**at least** the stated number. T10 gives the exact selected count,
strongness and longer-cycle exclusion. To infer equality for the graph
itself, observe directly that `gkPairsList` enumerates each ordered
pair $a<b$ passing `gkAdjBool`, once, and `gkEdges` forgets orientation.
Thus every edge is selected. At $k=3$ even this graph is the same up to
renaming. In the [#148 description](../strong-clique-c2k-free-delta-2k-2/README.md),
take the two nonadjacent vertices as the small side, the remaining two
core vertices as hubs and the twins as the other two large-side vertices.
For $k>3$ the orders differ by $k-3$. Describe the boundary correction
once and lead with $F_k$.

### E · Matching lemma

The statement is due to Cho, Choi, Kim and Park. A matching of
$2k$ edges forming a strong clique forces a $2k$-cycle for $k\ge3$. T30 gives the direct form
and the bound $|M|\le2k-1$ for a matching inside a strong clique of a
$C_{2k}$-free graph. No finite host or degree hypothesis is needed.
The [written repair, section 3](../strong-clique-cckp-lemma43-lean/proof/CORRECTED_PROOF_v2.md)
excludes the partner of $x$ from the transversal and permits a fresh choice
when either endpoint is eligible. In arXiv v1 the mate would otherwise
belong to a maximum choice, and a previously fixed choice can miss the
required edge. These are observations about the preprint argument.
The journal proof was outside this comparison. Attribute the lemma to the
authors and credit the dossier with a repaired proof and formalization.
The original C6 stack uses `CCKP43`. The general and C8 stacks use
the modular `KGen.CCKP43M` version (T31). The citation in #410 does
not describe the separate proofs in #157 or #177.

## Prior work and release decision

[Cranston v4, Conjecture 29](https://arxiv.org/pdf/2210.05915v4#page=20)
includes $d=2k-2$ for every $k\ge3$. The one-hub bipartite example
of [Cames van Batenburg, Kang and Pirot](https://arxiv.org/pdf/1903.06087#page=3)
only ties the target there. [Cho et al., Theorem 1.5](https://arxiv.org/pdf/2003.10139#page=4)
give the same leading coefficient with a larger additive term.
[Lu et al., Theorem 1.3](https://arxiv.org/pdf/2611.38638#page=3) give
a general quadratic bound, 45 at six. Their extremal blow-up contains
the forbidden cycle here. See the [dated searches and implication checks](SEARCH.md)
for the exact comparisons. Retain the refutation, the exact C8 profile
and the proved equality ranges. Withdraw any suggestion that the
full repaired range, a new matching lemma, or uniqueness of the host
has been established. If an earlier example already implies the excess,
remove the discovery claim and lead with the certified profile and ranges.

## Declaration index

The last column links to **verbatim hypotheses and conclusions**, including
section variables. Full commit IDs and line links occur there and in
each source URL. The common pin `c8cec2d7c635ef5e67f8679d77d8278278858c02`
is the #314 merge on master, distinct from its head
`e6393f54380187d4bed012df17b82a2cced7e19f`. I compared each corresponding
Lean directory with the live PR head, including #226
`99e624c682b53c7d7638a1b3960e9a1b178b8c3f` and #214
`a5d888222c6ddeb0cfe29c46ae2f65b545d5c2df`. The carried sources agree.
[Replay and evidence grades](REPLAY.md) distinguish fresh checks,
pinned historical checks and conditional or written claims.

| Claim and PR | Declaration | Pinned file | Verbatim |
|---|---|---|---|
| C8 profile · #157 | `C8Profile.exact_profile`<br>`C8Profile.upper`<br>`C8Profile.six_exceeds_formula` | [Final.lean](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Final.lean#L73) · `da5b02b57` | [T01](STATEMENTS.md#t01) |
| C8 domain · #157 | `C8Profile.target`<br>`C8Profile.sizes`<br>`C8Profile.Free`<br>`C8Profile.tail_eq` | [Profile.lean](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean#L16) · `da5b02b57` | [T02](STATEMENTS.md#t02) |
| C8 proximity · #157 | `C8Skeleton.StrongEdges` | [Profile.lean](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Profile.lean#L5) · `da5b02b57` | [T03](STATEMENTS.md#t03) |
| C8 attainment · #157 | `C8Profile.attained` | [Small.lean](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/Small.lean#L107) · `da5b02b57` | [T04](STATEMENTS.md#t04) |
| C8 example · #157 | `C8Deg6Witness.cap`<br>`C8Deg6Witness.exact_at`<br>`C8Deg6Witness.card`<br>`C8Deg6Witness.strong_edges`<br>`C8Deg6Witness.c8_free` | [C8DegreeSixWitness.lean](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/lean/MathProofs/C8StrongClique/C8DegreeSixWitness.lean#L23) · `da5b02b57` | [T05](STATEMENTS.md#t05) |
| D · exact excess · #185 | `STRC6.fk_conj7_gap_mathlib` | [lean/FkBridge.lean](https://github.com/derekblair/math-proofs/blob/9ab489ab73a57509dbcb0bba3cbeef01f373c80a/research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkBridge.lean#L340) · `9ab489ab7` | [T06](STATEMENTS.md#t06) |
| D · one chord · #171 | `OneChordFamily.boundary_counterexample`<br>`OneChordFamily.card_edges` | [OneChordCounterexample.lean](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L370) · `d07694461` | [T07](STATEMENTS.md#t07) |
| D · identification · #411 | `BoundaryIso.iso` | [BoundaryIso.lean](https://github.com/derekblair/math-proofs/blob/335ac12848b89d4312b9e6ede108da8ab6497860/research/dossiers/even-cycle-strong-clique/BoundaryIso.lean#L47) · `335ac1284` | [T08](STATEMENTS.md#t08) |
| D · earlier +1 · #148 | `STRC6.conj7_false_mathlib`<br>`STRC6.IsStrongCliqueMathlib`<br>`STRC6.gk_maxDegree_eq` | [lean/GkBridge.lean](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkBridge.lean#L316) · `f11e351d4` | [T09](STATEMENTS.md#t09) |
| D · count and cycles · #148 | `STRC6.gk_refutes_conj7`<br>`STRC6.gk_strongClique`<br>`STRC6.gk_cge_free` | [lean/GkDisproof.lean](https://github.com/derekblair/math-proofs/blob/f11e351d4c33063b288ae31b13aa1549c1d0bcd4/research/dossiers/strong-clique-c2k-free-delta-2k-2/lean/GkDisproof.lean#L1238) · `f11e351d4` | [T10](STATEMENTS.md#t10) |
| A · threshold · #226 | `KGLow.threshR1` | [KGLow/Staircase_Arith.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Staircase_Arith.lean#L26) · `c8cec2d7c` | [T11](STATEMENTS.md#t11) |
| A · upper bound · #226 | `KGLow.c2kfree_strongClique_le` | [KGLow/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Main.lean#L28) · `c8cec2d7c` | [T12](STATEMENTS.md#t12) |
| A · attainment · #226 | `KGLow.hairyKDelta_sharp`<br>`KGLow.hairyKDelta_attains_theoremR1` | [KGLow/Sanity_HairyK.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Sanity_HairyK.lean#L183) · `c8cec2d7c` | [T13](STATEMENTS.md#t13) |
| A · structure · #226 | `KGLow.c2kfree_strongClique_stability`<br>`KGLow.c2kfree_strongClique_unique_extremal` | [KGLow/StabilityUnique.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/StabilityUnique.lean#L161) · `c8cec2d7c` | [T14](STATEMENTS.md#t14) |
| A · Woodall · #226 | `KGLow.woodall_thm4_cycles` | [KGLow/Woodall_Thm4.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/Woodall_Thm4.lean#L288) · `c8cec2d7c` | [T15](STATEMENTS.md#t15) |
| A · predecessor · #220 | `KGen.c2kfree_strongClique_le` | [KGen/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-lean/lean/KGen/Main.lean#L24) · `c8cec2d7c` | [T16](STATEMENTS.md#t16) |
| B · d ≥ 11 · #204 | `LD3.c6free_strongClique_le` | [LD3/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/Main.lean#L53) · `c8cec2d7c` | [T17](STATEMENTS.md#t17) |
| B · d ≥ 10 · #208 | `LD10.c6free_strongClique_le_d10` | [LD10/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta10-k3-lean/lean/LD10/Main.lean#L53) · `c8cec2d7c` | [T18](STATEMENTS.md#t18) |
| B · d ≥ 8 · #281 | `LD8.c6free_strongClique_le_d8` | [LD8/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta8-k3-lean/lean/LD8/Main.lean#L43) · `c8cec2d7c` | [T19](STATEMENTS.md#t19) |
| B · d ≥ 7 · #214 | `LD7.c6free_strongClique_le_d7` | [LD7/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta7-k3-lean/lean/LD7/Main.lean#L46) · `c8cec2d7c` | [T20](STATEMENTS.md#t20) |
| B · d ≥ 5 · #177 | `C6Skeleton.StrongEdges`<br>`C6Skeleton.strong_clique_c6_upper`<br>`C6Skeleton.strong_clique_c6_attains` | [C6Sharp.lean](https://github.com/derekblair/math-proofs/blob/cde0700bbc61b4a6f5a598285bbd78178ca46348/research/dossiers/c6-strong-clique/C6Sharp.lean#L651) · `cde0700bb` | [T21](STATEMENTS.md#t21) |
| B · conditional cap 4 · #151 | `Erdos149.c6free_strong_clique_bound_deg4_mathlib` | [lean/SoundnessC6.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta4/lean/SoundnessC6.lean#L209) · `c8cec2d7c` | [T22](STATEMENTS.md#t22) |
| B · conditional cap 5 · #152 | `Erdos149.c6free_strong_clique_bound_deg5_mathlib`<br>`Erdos149.hairyK5_sharpness` | [d5_batch/SoundnessC6_D5.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta5/lean/d5_batch/SoundnessC6_D5.lean#L101) · `c8cec2d7c` | [T23](STATEMENTS.md#t23) |
| B · conditional cap 6 · #217 | `D6.c6free_strong_clique_bound_deg6_mathlib`<br>`D6.hairyK5_d6_sharpness` | [D6/SoundnessC6_D6_Mathlib.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/SoundnessC6_D6_Mathlib.lean#L145) · `c8cec2d7c` | [T24](STATEMENTS.md#t24) |
| C · d ≥ 14 · #226 | `KGLow.c8free_strongClique_le_d14` | [KGLow/K4_KST_N15.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/K4_KST_N15.lean#L265) · `c8cec2d7c` | [T25](STATEMENTS.md#t25) |
| C · d ≥ 13 · #237 | `K4D13.c8free_strongClique_le_d13` | [K4D13/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta13-k4-lean/lean/K4D13/Main.lean#L22) · `c8cec2d7c` | [T26](STATEMENTS.md#t26) |
| C · d ≥ 12 · #244 | `K4D12.c8free_strongClique_le_d12` | [K4D12/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta12-k4-lean/lean/K4D12/Main.lean#L23) · `c8cec2d7c` | [T27](STATEMENTS.md#t27) |
| C · d ≥ 11 · #265 | `K4D11.c8free_strongClique_le_d11` | [K4D11/Main_D11.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Main_D11.lean#L31) · `c8cec2d7c` | [T28](STATEMENTS.md#t28) |
| C · 56 edges · #265 | `K4D11.boundary_k4_d11` | [K4D11/Sanity_D11.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c8-free-delta11-k4-lean/lean/K4D11/Sanity_D11.lean#L39) · `c8cec2d7c` | [T29](STATEMENTS.md#t29) |
| E · matching · #188 | `CCKP43.cckp_lemma43`<br>`CCKP43.cckp_lemma43_mathlib` | [CCKP43/Claim46_Main.lean](https://github.com/derekblair/math-proofs/blob/f0715f80022a1b7f1f23576da502c88ca5fb6db6/research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claim46_Main.lean#L637) · `f0715f800` | [T30](STATEMENTS.md#t30) |
| E · modular version · #226 | `KGen.CCKP43M.cckp_lemma43_mathlib` | [CCKP43M/Main.lean](https://github.com/derekblair/math-proofs/blob/c8cec2d7c635ef5e67f8679d77d8278278858c02/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGen/CCKP43M/Main.lean#L237) · `c8cec2d7c` | [T31](STATEMENTS.md#t31) |
| C · separate draft cap 10 · #269 | `K4D10Z.c8free_strongClique_le_d10` | [K4D10Z/Thm.lean](https://github.com/derekblair/math-proofs/blob/6aaa8362938ce9fbd4c2410632aff8c89512b166/research/dossiers/strong-clique-c8-free-delta10-k4-wip/lean/src/K4D10Z/Thm.lean#L21) · `6aaa83629` | [T32](STATEMENTS.md#t32) |
