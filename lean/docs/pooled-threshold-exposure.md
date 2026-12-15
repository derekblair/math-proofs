# Exact dealer entropy for pooled threshold exposure

[Paper](../../preprints/pooled-threshold-exposure/paper.pdf) · [Source](../../preprints/pooled-threshold-exposure/paper.tex) · [Verification](../../VERIFY-174.md) · [Original argument](../../research/pq-pooled-exposure-threshold-jets/PROOF.md)

Import `MathProofs.PooledExposure`. The results live in the namespace `PooledExposure`. The main entry point is [`headline`](../MathProofs/PooledExposure/Main.lean).

## What is minimized

Context `j` has `n j` cells and one secret in a common finite field `F` of order `q`. The local threshold is `k j + 1` with `1 ≤ k j < n j`. A roster selects distinct local indices. Cell identity includes the context. Write `K = ∑ j, k j` and `b = min K (max B (max j, k j))`. The empty maximum is zero.

The minimum Shannon entropy of an independent finite dealer seed is **`b log₂ q` bits** for either privacy requirement below, subject to the stated field conditions for attainment. The lower bound allows arbitrary share alphabets, nonlinear encoders and nonuniform seeds. The attaining dealer uses one field word per cell.

| [Model](../MathProofs/PooledExposure/Model.lean) | Meaning |
|---|---|
| `Recovers` | Agreement on any more than `k j` shares of group `j` forces equality of that secret for arbitrary two secret vectors and seeds. |
| `SameView` | Every predicate depending only on the listed cells has the same probability for the two secret vectors. |
| `Private` | The entire vector is private on a capped roster if it lies in one context or has size at most `B`. A capped roster contains at most `k j` cells in each group. |
| `Mixed` | Charge `∑ j, min (A j).card (k j)` at most `b` permits qualified contexts. If two secret vectors agree on these contexts then the whole roster has the same law. Ordinary privacy follows by `Mixed.private`. |
| `Law.bits` | Shannon entropy in bits of the fixed law on the finite seed type. Zero weights contribute zero. |

## How the lower bound works

[`one_cell`](../MathProofs/PooledExposure/Atom.lean) fixes a target view and a next cell. Extend the preceding prefix to a private auxiliary roster with exactly the current cap in that group, avoiding the next cell. Hold its proposed reply fixed. The possible auxiliary views for the different values of the current secret are disjoint by recovery. Each value contributes at least the probability of the prescribed enlarged prefix, by privacy of both observations. That probability is at most the old prefix probability divided by `q`.

[`fill`, `part` and `pooled`](../MathProofs/PooledExposure/Lower.lean) implement the required ordering. Below the largest cap, use a single context. Otherwise, the induction takes off a whole group at the end, leaving the only potentially partial group first. For any particular seed choose its output as target. The event at the end contains that seed, so `atom_bound` gives `μ.w r ≤ q⁻ᵇ`. Summing the resulting log bound yields `lower`. The converse has no field-size restriction.

## How the upper bound works

1. [`Large` and `parameters`](../MathProofs/PooledExposure/Main.lean) require a subfield `E` with at least as many elements as contexts and at least `n j` nonzero points per context. For every capped count vector `e` of total `b` the extension degree must strictly exceed `∑ j, e j * (k j - e j)`. A primitive element gives a nonzero scale of sufficient degree, with a separate degree-one argument. No nonsingularity test is assumed.
2. [`Parameters.deal`](../MathProofs/PooledExposure/Scheme.lean) evaluates a degree-at-most-`k j` polynomial with the prescribed secret as constant. Its coefficient of degree `a + 1` is the `a`th Hasse derivative of the common seed polynomial at the context point, scaled by `εᵃ`. Evaluating at nonzero distinct points gives `recovers` and `determined`.
3. [Weights](../MathProofs/PooledExposure/Weights.lean) bounds the sum of distinct orders in each block. [Determinant](../MathProofs/PooledExposure/Determinant.lean) expands in rows, drops repeated jets and removes the forced power of the scale. The remaining constant coefficient is the determinant with each block truncated at its row count.
4. [Hermite](../MathProofs/PooledExposure/Hermite.lean) proves that initial jet vanishing forces divisibility by pairwise coprime powers of linear factors. [Rank](../MathProofs/PooledExposure/Rank.lean) first uses local Vandermonde matrices and then this divisibility to prove the truncated determinant is nonzero. The minimal-polynomial degree prevents the remaining polynomial from vanishing. [Scales](../MathProofs/PooledExposure/Scales.lean) separately bounds the number of exceptional choices by the number of full capped rosters times the degree bound.
5. [Square](../MathProofs/PooledExposure/Square.lean) proves every capped projection of size `b` is bijective on seeds for fixed secrets. [Privacy](../MathProofs/PooledExposure/Privacy.lean) retains the first cap's worth of cells in each qualified group, extends the retained roster to size `b` and couples the two tables using the inverse bijection. Interpolation supplies the remaining replies.

## Adaptive observations and the concrete example

[Transcript](../MathProofs/PooledExposure/Transcript.lean) gives the exact probability `q^(-charge)` of each prescribed view consistent with a polynomial of the required degree and constant in every qualified context. Inconsistent views have probability zero. [`Tree.exact_history`](../MathProofs/PooledExposure/Adaptive.lean) proves this formula for classical decision trees that stop, deny or read and branch on the answer. A fixed history is characterized by agreement on the distinct cells it reads. The tree specifies any public policy, and the bound requires the history's charge to fit. Permission to qualify must be enforced separately.

[`Tree.simulation`](../MathProofs/PooledExposure/Online.lean) multiplies the simulator’s reply probabilities along that same path. A fresh cell under the cap contributes `1/q`, a repeat or denial contributes one, and a fresh cell past the cap must match interpolation using just the observed points and that context’s released secret. The equality holds even on histories of probability zero.

[`Example.optimum`](../MathProofs/PooledExposure/Example.lean) proves an optimum of 1,024 bits for eight groups of fifteen cells, threshold five, budget eight. It constructs the embedding of a 16-element field into a field of order `2^128`, proves the extension degree is 32 and checks that the maximum width is 24.

These results concern single-use information-theoretic sharing and classical histories. They do not certify a transport protocol, a physical device model, a quantum-state simulator or the separate matching-policy and header claims on PR #174.
