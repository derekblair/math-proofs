# Pathwise monotone coupling of survival-conditioned linear extensions

December 7, 2026. This follow-up strengthens [DeletedPrefixHazards.md](DeletedPrefixHazards.md): not just a coupling of final prefix *sets*, but a coupling of the entire two extension *words*, with nested prefix sets at every time. It also proves an exact mixed-rank deletion inequality that the naive same-horizon Fishburn square does not imply. Complete written derivation from the preceding deleted-prefix and mixed-endpoint theorems; no end-to-end Lean formalization or priority claim. The full 1/3–2/3 conjecture remains open.

## 1. Conditional first-choice dominance

Let Q be any finite poset, U any subset, I an ideal disjoint from U, and p≥1. Assume there exist extensions of Q−I and Q whose first p elements avoid U. For a retained element y∈Q−I, define

    f_{Q,p,U}(y)=P(first label is y | first p labels avoid U).

Then the exact componentwise inequality is

    f_{Q−I,p,U}(y) ≥ f_{Q,p,U}(y).                 (1)

For p=0 the analogous unconditional inequality (with an additional factorial size factor) is the usual Fishburn filter consequence. The condition concerns the same number of *remaining* positions in the two posets, not an absolute rank shifted by |I|. If a survival event is empty, no conditional law is defined; it is not treated as a zero-probability conditioning.

**Proof for one deleted minimum x∉U.** Use the deleted-prefix coupling of the preceding report for the conditional prefix sets A of Q and B of Q−x, both size p and U-avoiding. The lift J=B∪{x} contains A and has one more label: J=A∪{d}. Conditional on a prefix set, the order of its p labels is uniform, because each prefix ordering has the same number of suffix completions. Thus the first-choice probabilities in (1) are expectations of the first-element endpoint probabilities of A and B.

Fix a coupled pair. If y∉A, the lower endpoint probability vanishes. If d=x, then B=A and the two endpoint probabilities agree. Otherwise x∈A, y∈A−x=C, and B=C∪{d}. It suffices to consider y minimal in A. It is then minimal in C and B: d cannot precede y, since A is an ideal not containing d. Removing the distinct minimum x from A increases the first probability of y by at least p/(p−1) by the factorial Fishburn filter inequality. Adding the maximal d to C can decrease the first probability of y by at most the reciprocal factor (p−1)/p, using the proved mixed-endpoint theorem (DeletedPrefixHazards.md, (5)) with y minimal and d maximal in B:

    (p−1)e(B)e(C−y) ≤ p e(B−y)e(C).

Consequently first_B(y) ≥ first_A(y), pointwise on the coupling. The common-set case is empty when p=1, so no division by zero. Integrating proves (1). Delete any ideal I in a linear-extension order and iterate; every intermediate survival law is nonempty if the final one is, by prepending the deleted ideal. QED.

Equivalently, if H_R(k) is the count of extensions of R whose first k−1 labels avoid U, and x,y are distinct minima outside U, then for every p≥1 with defined conditionals,

    H_Q(p+1) H_{Q−x−y}(p) ≥ H_{Q−x}(p+1) H_{Q−y}(p).      (2)

Taking p=1 and U empty recovers the unconditional comparison. In contrast to the failed same-horizon square, (2) has an essential one-step horizon shift. It does not follow by merely multiplying independent log-concavity bounds.

## 2. Monotone coupling of whole words

Let D be an ideal of Q disjoint from U, with both survival events for the same fixed horizon p nonempty. Choose uniform extensions of Q and Q−D conditioned on the first p labels avoiding U. There exists a coupling (π,σ) for which, simultaneously at every integer time t≥0,

    {first min(t,|Q|) labels of π}
      ⊆ D ∪ {first min(t,|Q−D|) labels of σ}.          (3)

In particular every retained y satisfies pos_σ(y)≤pos_π(y) simultaneously. This is a coordinatewise stochastic order on the entire retained-rank vector, not simply separate first-hit probability inequalities.

**Construction.** Initially the lower prefix is empty and the lifted upper prefix is D. Suppose the constructed prefixes are A⊆J. As long as the upper word has not finished, generate the next label in each word by the exact conditional continuation law. For t<p this is first-choice law in the remaining poset conditioned on avoidance for p−t more steps; conditional on the realized prefixes this is exactly the remaining law, without any multiplicity bias. For t≥p, use the ordinary unconditional first-choice law. The difference J−A is an ideal in Q−A; before the horizon it avoids U since D, A and J avoid U. Both remaining laws are nonempty, because all prefixes produced with positive probability are completable.

For any possible lower next label y not in J, the corresponding upper next-label probability is at least the lower one by (1), or by unconditional Fishburn after the horizon. Match exactly that lower mass to the same label upstairs. Subtract all matched masses. Every positive leftover lower probability now belongs to a label in J−A, and total leftover masses on both sides agree. Couple those residual masses arbitrarily. Whenever the lower chooses a retained label outside J, the upper chooses the same label; whenever the lower chooses one already in J, any upper choice preserves inclusion. Thus (3) is maintained. The marginal step distributions are exactly their own conditional laws, so by induction each generated word has the required distribution. After the upper word finishes, keep its lifted prefix equal to Q while finishing the lower word. QED.

This constructs a causal mathematical coupling, not a polynomial-time sampling algorithm: exact continuation counts may be computationally hard. The stationary deleted-prefix coupling was needed only to establish local conditional endpoint inequalities. Once those hold, the whole-word coupling follows by a sequential finite mass routing.

For any inclusion-increasing event on all prefix sets, or any coordinatewise nondecreasing function of the retained rank vector, (3) yields the corresponding expectation/stochastic inequality under both conditioned measures. In particular the entire vector of first-hit ranks of any chosen family of retained subsets is jointly stochastically earlier in Q−D. This includes simultaneous control of several observables, though it does **not** by itself prove a coupling when conditioning on several different avoidance deadlines (that is a distinct future question).

## 3. Exact replay and proof scope

`node conditional-prefix-path-replay.cjs` checks arbitrary generating subsets U (equivalent to their upper closures) and exact BigInt counts, including all naturally ordered DAG masks of order 2..5 and all subsets, plus 12,000 random instances through order 11. Results:

- 45,864 poset/filter fixtures.
- 158,150 defined mixed-rank comparisons (2), all passing, all strict in this finite test (no general strictness claim).
- 103,281 explicit nested-state next-label couplings: 18,933 conditioned and 84,348 ordinary.
- 82,702 matched retained-label choices and 268,587 positive routed mass entries, all preserving idealness and inclusion; exact row and column marginals recovered.

[ConditionalPrefixPaths.lean](ConditionalPrefixPaths.lean) kernel-checks the cancellation of the two endpoint size factors and finite greedy residual mass conservation, standard axioms only. Theorems (1)–(3) still need a full combinatorial Lean formalization.

The proofs rely on the earlier independently reviewed deleted-prefix coupling (PR #262 at 072978e4 / 6dc05308) and opposite-endpoint correlation. The new conditional path theorem is a written result awaiting independent review and formalization. No claim of full conjecture resolution, priority, or unconditional multi-deadline extension.

A tentative stronger frontier is arbitrary label release times (several distinct avoidance deadlines). The single-horizon argument above does not establish it: the conditional distribution of prefix sets is no longer simply proportional to e(prefix)e(suffix). Do not assume the same stationary coupling is unchanged.

## 4. Sharp scope distinction: exact-hit conditioning fails

Replacing survival conditioning by an exact-hit condition is false even on five elements. Let Q be the chain 0<1<2 and two isolated labels 3,4. Let U={2,3}, a genuine upset, delete minimum x=0 (outside U), and consider y=4. Condition on first U hit exactly at rank 2, not on merely avoiding U for the preceding step.

The complete valid words in Q are

    03124, 03142, 03412, 43012.

After deleting 0 they are

    1234, 1243, 1324, 1342, 4312.

Thus first-choice probability of 4 *decreases* from 1/4 to 1/5. In particular the desired coordinatewise word coupling is impossible for exact-hit conditioning, by the event that the retained label 4 occupies the first position. This is not a counterexample to (1) or the survival-conditioned whole-word theorem. Exact tiny list enumeration and its strict cross product are kernel-checked in ConditionalPrefixPaths.lean, using a transparent recursive permutation generator and no extra axioms beyond propext. This shows why the single avoidance event in the proved theorem must not be casually replaced by general rank conditioning.
