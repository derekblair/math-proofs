# Erdős–Gyárfás in diameter four with one or two exceptional degrees: the radius-three theorem in Lean and a reduction to finitely many orders

[`paper.tex`](paper.tex) and [`paper.pdf`](paper.pdf) record the results of pull request
#140 (`research/eg-diameter-four-hubs/`) at the scope at which Lean establishes them. The
verification receipt is [`VERIFY-140.md`](../../VERIFY-140.md) at the repository root.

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
- **The reduction.** S, T and M each follow from two inputs. One is Theorem 5.1 of
  Ducoffe–Dumitru (arXiv:2609.28594v1), parts (1) and (3). The other is a finite gap
  proposition:
  - `SingleHubGap`: a hub of eccentricity four at orders 41–46;
  - `TwoDegreeFourGap`: two nonadjacent hubs at orders 42, 44, 46, 48;
  - `MixedHubGap`: orders 41, 43, 45, 47, 49.

  The Lean theorems are `singleHubTheorem_of`, `twoDegreeFourTheorem_of` and
  `mixedHubTheorem_of`.

The claims themselves are stated exactly in Lean (`SingleHubTheorem`, `TwoDegreeFourTheorem`,
`MixedHubTheorem`) but are **not proved there**. Lean uses two inputs it does not prove:
- Theorem 5.1 is an external computer verification and enters only as a hypothesis.
- The gap cases are settled in the dossier by written proofs and exact C++17 enumerations.
  These are replayed (`replay.sh`), not formalized.

The Lean proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. They have
no `sorry`, no `admit` and no `native_decide`. The repository's CI builds them through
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
