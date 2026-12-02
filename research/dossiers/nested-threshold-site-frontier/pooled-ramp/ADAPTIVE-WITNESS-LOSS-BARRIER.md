# Exact loss barrier for preselected shift witnesses in the 151-position code

**Status:** written proof, exact integer evaluation, not Lean or independently reviewed. This is a lower bound on a proof method, not a break of the code or a lower bound on every adaptive-security reduction. In particular, two-symbol recovery and perfect exposure privacy remain unchanged.

The [degree-layered construction](TWO-SYMBOL-LAYERED-DUAL.md), including the [mixed-width variant](MIXED-WIDTH-BOUNDS.md), uses 39 high-polynomial parity equations. Model a **shift witness** as a fixed normalization of the actual dual secret coordinate to 1, together with all nonzero slot entries of that dual codeword. In a preselected-witness reduction, choose this witness independently of the eventual exposure and retain the transcript only if no exposed slot is in its support. This is the single-witness capture step used in the earlier topology-certificate reduction; its probability is not an intrinsic advantage for an adversary.

## Exact minimax floor when the fully exposed domain is known to be 3

In the pinned placement, removing domain 3 leaves 102 eligible physical sites. Exposing 63 of these leaves exactly 39. The optimum over all distributions on preselected witnesses of the minimum survival probability over these exposures is exactly
`
1 / C(102,39) = 1 / 23774051550797942482109313600.
`

**Upper bound.** For a normalized shift, let y_x be the aggregate of the first coordinates over the slots of physical site x. These numbers and the secret 1 at x=0 satisfy a homogeneous Vandermonde system with rows for powers 0 through 38. If at most 38 of the y_x were nonzero, the at-most-39 distinct columns including zero would be linearly independent, a contradiction. Thus every witness has nonzero shares at 39 or more distinct physical sites. A witness using domain 3 is immediately rejected. Any other witness survives at most one of the uniformly random 39-site residual sets, and none if its site support exceeds 39. The mean survival is at most 1/C(102,39), so the minimum is at most this value for any distribution on witnesses.

**Matching distribution.** Uniformly choose 39 of the 102 sites and take all slots not in domain 3 at these sites. This is a primal-qualified set by the construction. A linear expression for P(0) from its rows gives a dual codeword with secret coordinate 1 by negating the expression coefficients; the support lies in the chosen sites and avoids domain 3. By the upper-bound argument all 39 chosen sites must occur in the support. For each final exposure exact at the stated budget, precisely one of these site sets survives. Smaller legal exposures cannot decrease the floor.

This is roughly 94.263 bits of loss even knowing in advance which credential domain is fully exposed. It applies to any sampling tactic for index-independent preselected shift witnesses, not just uniform sampling, and to grouped masks that must hide every shifted site. It does not rule out schemes with different check rows, adaptively programmed reductions, non-committing or selective-opening encryption, or other proof techniques.

## A computable bracket for both simultaneous exposure profiles

For each whole-domain set G of size one or two, let n_G be the number of physical sites meeting some domain outside G, and set k_G=n_G-c_G, with c_G equal to 63 or 28. For the pinned topology there is one pair (n_G,k_G)=(102,39), three (103,40), and six (72,44). Use a single distribution: choose G with probability proportional to C(n_G,k_G), then choose a uniform k_G-subset of the eligible sites. Use the deterministic linear reconstruction witness from all outside-G slots on these sites. This samples every labelled pair (G, site subset) with probability 1/Z, where
`
Z = C(102,39) + 3*C(103,40) + 6*C(72,44)
  = 207428600234034220818464739240.
`
For any feasible final exposure, its actual whole-domain set and a k_G-subset of its undisclosed residual sites give at least one surviving choice. Thus 1/Z is a usable floor. If exact filtering probabilities are needed for this particular sampler, define support to be the entire reconstruction coordinate mask (including any zeros), and let b_G count the eligible sites that are not site-exposed and whose slots outside G avoid the fully exposed domains. Exact survival of that mask is sum_G C(b_G,k_G)/Z. These are integer operations; uniform drawing can use independently sampled fair bits with rejection. This gives an explicit approximately 97.389-bit loss upper bound for this capture step, within 3.126 bits of the unavoidable loss. There is no concrete security claim for any final wrapper.

## Consequence

The compact and more resilient 151-position scheme does not automatically inherit the substantially tighter witness-capture bounds of earlier, differently coded layouts. More aggressive sampling alone cannot remove this gap. A meaningful adaptive result for this code should change the reduction or use a suitable stronger primitive. Receiver-side adaptive security must be distinguished from static exposure and from sender-side selective opening; see [Brunetta, Heum, and Stam, SoK: Public Key Encryption with Openings](https://eprint.iacr.org/2023/1337).
