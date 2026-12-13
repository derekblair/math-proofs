# A two-atom obstruction to uniform retuning at degree 16

## Scope

On the specific 16-regular C384-based fixture in [draft #342, pinned construction](https://github.com/derekblair/math-proofs/blob/7b82cdb1b725b4a4b050d1113ff93788a653c46c/research/reports/2026-12-08-sheehan-joint-sharp-loads/README.md), for every deleted root the criterion (2.3) of [Liu–Liu–Ning](https://arxiv.org/html/2611.06985v1#S2) fails for some actual atom whenever the uniform weights satisfy 0 < 2β ≤ α < 1, with any 0 ≤ p ≤ 1. The regime 2β ≤ α is the one-edge cover constraint used in their proof; it is not assumed necessary for Harris's criterion itself. This is a written reduction and exact integer computation, not Lean certification, a priority claim, or a solution to Sheehan's conjecture. In particular, the graph has another Hamilton cycle and β > α/2, different weights, and other criteria remain outside the result.

## Two necessary event inequalities

Use the paper's notation μ(E)=α^|Z|β^|R|, Λᵢ for sums over distinct bad atoms, and Φ(E) for the product of opposite-coordinate factors 1+Λ. The normalized criterion is P(E)+P(E)Φ(E)/μ(E) ≤ 1. We only use the second nonnegative term.

The pinned graph has four 96-vertex blocks, two targeting either parity. The actual variable side B is the parity opposite the root. For a pure-positive atom, choose an intact block whose *target* parity equals the root parity, so its filler is on actual B. In an even-target block the green closed neighborhood of local vertex 62 is {32,34,…,58,62}; it is disjoint from actual B, and yields the 14-edge path from 31 through 59 (step two) plus edge {61,63}. The set {31,35,37,41,43,47,49,53,55,59,61} is a minimal cover: it meets every edge, and each selected vertex has a distinct edge on which it is the only selected endpoint. For an odd-target block add one to the labels. Each chosen variable belongs to 15 distinct pure-B closed green neighborhoods of the filler C46^7, with no other green closure containing it. Thus each has zero load 15α^15. Dropping the additive probability gives
`p ≤ β/(1+15α^15)`.

For a pure-zero atom, choose an intact block targeting actual B. Take the first B 16-set minus local vertex 7 in the odd-target case, or minus local vertex 0 in the even-target case. Each is the closed neighborhood of the omitted vertex's green missing-matching partner. Let P₀ be the product of the 15 factors 1+Λ₁(z) for this atom. Then
`1−p ≤ α/P₀^(1/15)`.
Each zero coordinate's two red A neighbors belong to the chosen block, including at the left boundary (local 1 or 2). Every closure containing either neighbor stays in that block and avoids the root. Any red neighbor outside the block involved in a constraint is on B, so it is not the deleted root. Consequently these Λ₁ polynomials are independent of the root outside the block and depend only on the gadget parity.

Combining the two inequalities would require `Q=α/P₀^(1/15)+β/(1+15α^15) ≥ 1`.

## Exact arithmetic excluding Q ≥ 1

The enclosed script reconstructs the pinned graph. It uses representative roots 0 and 1 and the corresponding zero lists: global {97,99,…,127} excluding 103, or {194,196,…,222}. It constructs exact polynomial factors 1+Λ₁(z) by enumerating closed neighborhoods and their minimal covers. A cover is enumerated recursively by adding a vertex of any presently unhit constraint, and at the end retained only if each selected vertex has a private constraint. Such a search includes every minimal cover: until the target cover has been found, it contains some vertex of each presently unhit constraint. Remove prohibited zero vertices from each constraint before branching, and deduplicate the final full (Z,R) specification globally. Coefficients count distinct events by (|Z|,|R|). A coefficient snapshot for the two zero lists is included separately.

For 0≤α≤15/16, use the dyadic rectangle [aL,aU]×[bL,bU], intersected with 2β≤α. If 2bL>aU, it is empty. Otherwise let bM=min(bU,aU/2) and c=1−bM/(1+15 aL^15)>0. The factors of P₀ have nonnegative coefficients, so it suffices to check the strict integer-equivalent inequality
`P₀(aL,bL) c^15 > aU^15`.
All endpoints are closed. A failed enclosure is split along its longer side; child rectangles cover their parent including the midpoint. The global denominator 16384 is fixed, with β bound aU/2 represented using a separate factor of 2 rather than rounded. The replay checks 737 and 808 sufficient boxes, respectively, and 20 empty boxes in each case. Maximum depth 19, none undecided.

For 15/16≤α<1, at least two of the zero coordinates have one loads ≥30βα^14 and ≥15βα^14 respectively. Thus P₀≥1+45βα^14. For 0≤β≤1/2, convexity bounds (1+β/4)^15 above by the chord 1+2β[(9/8)^15−1], which is at most 1+45βα^14 by the first boundary integer check. The second boundary check gives 1/(1+15α^15)≤α/(4+β) using β≤1/2. Hence Q≤α/(1+β/4)+αβ/(4+β)=α<1. This completes coverage of the stated parameter region, without logarithmic approximation or optimization.

## Replay and evidence

Run `node two-atom-certificate.cjs`; it uses only Node's built-in assertions and BigInt. Source SHA-256 `181784a1a0590240e12c05511f7a7657218fac844169b7186aa936c127ba0a56`. Author external replay exit 0. Peter independently checked the two-atom implication and high-α argument at the written stage; exact per-parity factor extraction, box replay and draft-head fidelity are still open for review. No Lean replay for this extension is asserted or requested in a new execution lane. #335/#342 remain unchanged.

Dated prior-art check (2026-12-08): this argument is tied to the exact weight and source criteria of Liu–Liu–Ning (Corollary 2.6 and Lemmas 3.5–3.7), not a general lower bound for LLL methods. No priority conclusion.

## Addendum (2026-12-09): Lean formalization

The sections above are the original submission, unchanged. Its statement that no Lean replay is asserted describes that submission. The headline theorem has since been formalized in Lean 4 with Mathlib, in this directory:

- `TwoAtomDefs.lean`: the statement-level definitions (the graph, ℬ_ρ, μ, Pr, Λ₀, Λ₁, Φ and criterion (2.3)).
- `TwoAtomData.lean`: untrusted certificate data, generated by `python3 gen_data.py TwoAtomData.lean`.
- `TwoAtomAnalytic.lean`: the zero-load polynomials, the box certificate with its soundness proof, and the high-α argument.
- `TwoAtomCert.lean`: the two atoms, with kernel checks of the certificate data.
- `TwoAtomBarrier.lean`: `TwoAtom.two_atom_barrier` (the headline, for every real p) and `TwoAtom.not_criterion`.

Build with `MATHLIB_PACKAGES=<dir> ./build-lean.sh [out]`, where `<dir>` is a `.lake/packages` directory holding prebuilt Mathlib for the repository pin. The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. It proves only the lower bounds Λ₀ ≥ 15α^15 and Λ₁ ≥ the snapshot polynomials; exhaustiveness of the enumeration is not formalized and is not needed. Details are in `paper.pdf`, Section 7, and in `VERIFY-343.md`.
