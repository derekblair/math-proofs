# Erdős–Gyárfás in diameter four with one or two exceptional degrees: the radius-three theorem and order bounds in Lean, and a reduction to finitely many enumerated cases

[`paper.tex`](paper.tex) and [`paper.pdf`](paper.pdf) record the results of pull request
#140 (`research/eg-diameter-four-hubs/`) at the scope at which Lean establishes them. The
verification receipt is [`VERIFY-140.md`](../../VERIFY-140.md) at the repository root (Parts I–VII).

## The dossier's claims

The graphs are finite connected simple graphs of diameter at most four. Triangles are allowed.
- **S, single hub.** One vertex has degree greater than three and all others are cubic. Then
  G has a cycle whose length is a power of two (a dyadic cycle), and a C4 or a C8 if the order
  exceeds 40.
- **T, two degree-four hubs.** Exactly two vertices have degree four and all others are cubic.
  Then G has a dyadic cycle.
- **M, mixed hubs.** One vertex has degree four, one has degree five, and all others are cubic.
  Then G has a dyadic cycle, and a C4 or a C8 if the order exceeds 40.

## What Lean proves

All of it is in
[`lean/MathProofs/ErdosGyarfas/DiameterFour/`](../../lean/MathProofs/ErdosGyarfas/DiameterFour/).
The scope document is
[`lean/docs/erdos-gyarfas-diameter-four-hubs.md`](../../lean/docs/erdos-gyarfas-diameter-four-hubs.md).

- **The radius-three theorem, in full** (`radius_three`). Let G be a finite connected simple
  graph and h a vertex with a neighbour. Suppose every vertex other than h is cubic and every
  vertex is within distance three of h. Then G has a C4 or a C8. No bound on the degree of h,
  on the diameter or on triangles is assumed.
- **Order bounds and parity.** A hub of eccentricity four forces order at most 46. In T the
  order is at most 48 and even. In M it is at most 49 and odd.
- **Adjacent hubs in T.** Deleting the edge between the two hubs leaves a cubic graph.
- **The rooted deficit identity** (`deficit_identity`). Take a root x. Suppose every vertex is
  within distance four of x, the vertices within distance two of x are cubic, and those at
  distance three have degree at least three. Then
  `n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t`. Lean derives the layer
  equations from the graph. Here `horizᵢ` is twice the number of edges inside layer i.
- **The dossier's written gap proofs.** In diameter at most four:
  - S with no C4 and no C8: the hub has eccentricity four and the order is at most 44
    (`card_le_44_of_single_hub`, from `SingleHubFar.card_le_44`; this covers orders 45 and 46);
  - T with nonadjacent hubs, no C4 and no C8: the order is at most 44
    (`card_le_44_of_two_degree_four`; orders 46 and 48);
  - M with no C8: the order is at most 45 (`card_le_45_of_mixed`; orders 47 and 49);
  - with no cycle hypothesis at all, T never has order 48 and M never has order 49
    (`false_of_top_order`).
- **Order 44 in S** (`SingleHub44.false_of_44`). With one hub of degree greater than three, all
  other vertices cubic, a vertex at distance four from the hub, and no C4 or C8, the order is not
  44. Consequently it is at most 43 (`card_le_43_of_single_hub`). The Lean proof formalizes the
  dossier's case analysis into charts AB, AC, Cs, Cn and F. All 297 rows, trying every hub
  placement and every odd degree 5, 7, …, 21, are refuted by certificates checked with
  `decide +kernel` through the sound checker `Completion.check_sound`.
- **Order 44 in T** (`TwoDegreeFour44.false_of_44`). With two nonadjacent degree-four hubs, no
  C4 and no C8, the order is not 44, so it is at most 42 (`card_le_42_of_two_degree_four`).
  The Lean proof follows its case analysis down to five labelled charts, A, B1h, B1s, B2s and
  B2c, with 249 rows (placements of the hubs), checked in the same way.
- **Order 43 in S** (`SingleHub43.false_of_43`). Under the same hypotheses, the order is not 43,
  so it is at most 42 (`card_le_42_of_single_hub`). Three folds are eliminated by cycle arguments.
  One horizontal edge and one fold give 54 labelled charts, with 3,006 placement-and-degree rows
  and 1,509,451 certificate nodes. The generic slot-indexed labelling avoids a symmetry quotient.
- **Order 42 in S** (`SingleHub42.false_of_42`). Under the same hypotheses, the order is not
  42, so it is at most 41 (`card_le_41_of_single_hub`). Four modules settle the order-42 cases:
  - `SingleHubHex42`: no far vertex lies on a C6 (`Residual.no_far_c6_of_42`), using one
    merged-tree chart with 21 rim labels and 168 kernel-checked rows (3,231,268 search nodes and
    1,051 cut pieces before degree sharing);
  - `SingleHubRim`: every far root is tight, has at most two folds, and therefore has an edge
    inside layer three (`Residual.horiz_three_of_42`);
  - `SingleHub42F`: one horizontal edge and two folds (`horiz₃ = 2, b₄ = 2`) give 86 feasible
    charts and 3,648 kernel-checked rows (293,897 certificate nodes, no cut pieces), leaving only
    two horizontal edges and no folds (`SingleHub42F.two_horiz_of_42`);
  - `SingleHub42H`: two horizontal edges and no folds (`horiz₃ = 4, b₄ = 0`) normalize under
    the 1,024 rooted-tree automorphisms preserving branch C (`SingleHub42H.Normalize`) to 29
    orbit representatives with 1,400 rows (175 hub positions, each sharing one hub-independent
    certificate across all eight odd degrees; 73 cut pieces below 8,000 nodes; 2,539,657 search
    nodes before degree sharing).
- **The certificates.** The untrusted generator is
  [`certgen.cpp`](../../research/eg-diameter-four-hubs/lean-certificate/certgen.cpp). It
  regenerates all 578 committed certificate modules byte for byte. The certificates use only
  `decide +kernel`, never `native_decide`. Order-44 rows and `SingleHub42F` rows use no holes;
  44 order-43 pieces, 1,051 `SingleHubHex42` pieces (before sharing), and 73 `SingleHub42H`
  pieces are separately checked and referenced by holes. At order 42, certificates that never
  mention the hub are shared across degrees via the proved `Completion.check_hub_degree` lemma.
- **The reduction.** S, T and M each follow from two inputs that Lean does not prove:
  - Theorem 5.1 of Ducoffe–Dumitru (arXiv:2609.28594v1), parts (1) and (3). Only its
    restrictions to the three profiles are used: `SingleHubSmall`, `TwoDegreeFourSmall`,
    `TwoDegreeFourAdjacent` and `MixedHubSmall`. Lean proves each of them from Theorem 5.1.
  - One residual proposition per claim, the part the dossier settles only by enumeration:
    - `SingleHubResidualGap41`: a hub of eccentricity four at order 41. It implies
      `SingleHubResidualGap42Horiz`, `SingleHubResidualGap42NoFarC6`, `SingleHubResidualGap42`,
      `SingleHubResidualGap43` and `SingleHubResidualGap`
      (`singleHubResidualGap_horiz_of_41`, `singleHubResidualGap_of_41`, and the earlier chain);
    - `TwoDegreeFourResidualGap42`: two nonadjacent hubs at order 42. The previous
      `TwoDegreeFourResidualGap`, at orders 42 and 44, follows from it
      (`twoDegreeFourResidualGap_of_42`);
    - `MixedHubResidualGap`: orders 41, 43 and 45.

  The Lean theorems are `singleHubTheorem_of_residual41`, `twoDegreeFourTheorem_of_residual42`
  and `mixedHubTheorem_of_residual`, which use Theorem 5.1. The
  `singleHubTheorem_of_small_residual41`, `twoDegreeFourTheorem_of_small_residual42` and
  `mixedHubTheorem_of_small_residual` forms use only the restrictions. Every earlier theorem and
  proposition remains available with an unchanged statement.

The claims themselves are stated exactly in Lean (`SingleHubTheorem`, `TwoDegreeFourTheorem`,
`MixedHubTheorem`) but are **not proved there**. Lean uses two inputs it does not prove:
- Theorem 5.1 is an external computer verification and enters only as a hypothesis.
- The dossier settles the residual cases by exact C++17 enumerations. These are replayed
  (`replay.sh`), not formalized.

The Lean proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. They have
no `sorry`, no `admit` and no `native_decide`. The order-42, order-43 and order-44 certificates are checked
by `decide +kernel`, which the Lean kernel evaluates. The repository's CI builds them through
`lean/Mathproofs.lean`.

The paper makes no claim about the general conjecture and no priority claim.

## Build

The PDF was built offline with Tectonic 0.17.0 and its cached bundle. No TeX installation was
used or changed:

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs --outdir <dir> paper.tex
```

That `SOURCE_DATE_EPOCH` is 2026-12-10T00:00:00Z. With it, repeated builds are byte-identical.
`VERIFY-140.md` records the page count, the fonts and the digest.
