# Conditional Shepp bound at the first fork

**Scope:** an unbounded structural reduction for minimal-width approaches to the finite-poset 1/3–2/3 conjecture. It does not settle width three or the full conjecture. The generalized count and the sliding argument are written proofs; the Lean file verifies the decisive integer inequalities for one and two competitors only.

## Chain-ideal frontier inequality

Take a finite poset and use the uniform law on its linear extensions. Let I be a nonempty chain order ideal a₁ < … < aₜ, put a = aₜ, and let B be the set of minimal elements outside I. Fix b ∈ B with a incomparable to b, and enumerate B without b as c₁,…,cₘ. The predecessors of b are the first r elements of I for some r < t, because b is minimal outside I. Put s = t−r, p = Pr(a precedes b), and uᵢ = Pr(cᵢ precedes b). If every uᵢ < p, then

    s p ∏ᵢ (1 − uᵢ/p) ≤ 1 − p.

Proof: let q be the probability that the word starts a₁,…,aₜ,b. Equivalently, a precedes b and b precedes all cᵢ: if an outsider comes first before b, it must be minimal outside I. To bound q, first condition on a preceding b. The conditional law is *exactly uniform* on the extensions of the poset obtained by adjoining a < b and taking transitive closure. In that poset, apply Shepp's common-pivot inequality iteratively: conditioning on each previous b < cⱼ again only adjoins a comparison. Thus the conditional probability of all b < cᵢ is at least the product of their individual conditional probabilities. These factors are at least 1−uᵢ/p. The iteration is legitimate since the individual factors are positive; any comparability that becomes forced is also harmless. Hence q ≥ p∏ᵢ(1−uᵢ/p).

For each literal prefix counted by q, slide b into any of the s slots just before aᵣ₊₁,…,aₜ. All these moved words are extensions: the predecessors of b stay before it, and only incomparable elements are crossed. All images are distinct, because the slot of b is visible and moving it back to the end of the chain prefix recovers the source. Every image has b before a. It follows that sq ≤ 1−p. This proof never treats conditioning on an arbitrary past as preserving marginal probabilities.

If p>2/3 and all uᵢ<1/3, the inequality forces s<2^(m−1). For m=0 read this as s<1/2, using the empty product. In particular, at most one competitor is impossible, and exactly two force s=1. Applying XYZ *without conditioning on a<b* only gives s≤2 in the two-competitor case; changing the underlying poset first is the step that eliminates the two-slot case.

## Consequence for width three

In any counterexample the strict >2/3 majority comparisons give a total order extending the poset: a cyclic majority triangle would have its three comparisons simultaneously true with positive probability, by the union bound. Take the first adjacent incomparable pair a,b in that order, and let I be the prefix ending at a. It is both an order ideal and a chain. All other elements of B occur after b in the majority order, so the strict hypotheses above hold. The set B is an antichain, so width three forces exactly three members of B and s=1. Consequently the first incomparable adjacent pair has **identical strict predecessor sets**. Dually, the last incomparable adjacent pair has identical strict successor sets. Moreover at least one of the two other frontier vertices is above a: otherwise a and the three frontier vertices are a four-element antichain.

This is a reduction to a common-predecessor fork at the bottom and a common-successor fork at the top, not a peeling theorem. Removing an arbitrary common predecessor set can change the law of the remaining order. The bounds count only the slots past the last predecessor of b, and impose no bound on the total length of the initial chain. The exact width-three witness in the replay satisfies all three local strict comparisons with s=1 (but is not a counterexample to the conjecture). In particular the local margins used here alone cannot exclude the remaining fork. The direct next question is whether the bottom and top fork structures, together with the remaining frontier constraints and width three, can coexist without a balanced pair elsewhere.

## Checks and references

- Lean 4.36 verifies the integer-count step with the printed standard Lean axioms, no sorry or native decision. It does not verify Shepp's theorem, the conditional sampling lemma, the sliding injection, or the general poset statement.
- The Node replay enumerates 5,231 naturally labelled posets/fixtures, checks 45,505 chain-ideal forks and 302,942 distinct sliding images, and includes an exact literal width-three local witness (6,823 extensions). It checks the conditional product using true joint counts, not floating point.
- [Shepp, The XYZ Conjecture and the FKG Inequality](https://doi.org/10.1214/aop/1176993791) supplies the pairwise inequality. [Sah's width-two theorem](https://arxiv.org/abs/1811.01500) is substantially stronger than merely obtaining a balanced pair at width two. The [Left to Solve entry](https://lefttosolve.com/p/Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3) identifies the full target; it does not certify priority. A supported public index was checked on Dec. 4; no claim about first discovery or actual Google coverage is made.
