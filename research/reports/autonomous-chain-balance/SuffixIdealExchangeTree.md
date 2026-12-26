# Coupling suffix-ideal weights by exact exchanges

This extends the weak-order and saturation closure certificates. It is a partial bounded-incomparability result, not a proof of the full 1/3–2/3 conjecture.

## General exchange lemma

Let B be the induced tail of a naturally labeled finite poset P with maximum incomparability degree D, and let I be an order ideal of B of size k. If I is not the natural prefix of length k, let a be the least missing tail label and b the greatest label in I. Then a<b. Every predecessor of a is in I, b has no successor in I, and a and b are incomparable (otherwise I would contain a). Consequently J=(I−{b})∪{a} is an order ideal. Repeated replacement decreases the sum of labels and reaches the natural prefix of size k.

Put R=B−(I∪J). The suffix counts W(I)=e(B−I)=e(R+a) and W(J)=e(R+b) satisfy

    1 <= W(I)/e(R) <= D+1-c(a)-m(I,a)
    W(J) >= e(R).

Here c(a) is the number of prefix vertices known incomparable to a, and m(I,a)=|{x in I : x>a}|. All these m vertices are incomparable to a, as follows from the ideal property; c and m are disjoint subsets of the full incomparability neighborhood. Each extension of R has at most one plus the remaining number of incomparable vertices as insertion positions for a: a is minimal in R+a and can be inserted only before the first successor. The lower bound follows from prepending a; analogously b is minimal in R+b and can be prepended. Thus

    W(I) <= (D+1-c(a)-m(I,a)) W(J).

No probabilistic assumption is needed. Actual weights are strictly positive and the actual ideal set is closed under this exchange. This couples different first-k suffix-ideal groups, which previously had independent arbitrary nonnegative weights.

## Exact tree lower bound

Fix nonnegative integer comparison coefficients lambda, and let C_I be the weighted sum of signed lower counts over all admissible actual first-k orderings of I, using sign 3 * certified reversed count - total count. For two tail labels both outside the observed first k, their unobserved reversals are scored as zero, so the signed total is a lower bound for the true comparison score. Every present I contains its natural sorted ordering. Its actual orders satisfy the weak-order implications and forced reversibility rules from the earlier report. The exact minimum L_I over all permitted closed subsets required to contain that sorted ordering is a lower bound for C_I; compute it using a constrained minimum cut with all integer capacities. Impossible groups can be removed. Empty groups are allowed to have weight zero; a present child has a present parent.

For each group's canonical exchange parent as above, define R_I=D+1-c(a)-m(I,a), and compute recursively from leaves

    F_I = L_I + sum_{children H} min(0,R_H F_H).

For any actual completion, each subtree contributes at least W(I) F_I. Proof: if I is absent, all its descendants are absent. Otherwise W(H) F_H >= 0 if F_H>=0; if F_H<0, W(H)<=R_H W(I) implies W(H) F_H >= R_H W(I) F_H. Add the lower bound W(I)L_I and induct. The natural prefix root is present with positive weight. Handle each possible k=min(D,|B|) independently; a finite short tail does not license any assumption about infinite tail weights.

Therefore a nonzero lambda with every possible root F_I>=0 guarantees an incomparable reversed comparison probability at least 1/3; strict positivity at each root guarantees >1/3. Comparisons that turn out comparable only have negative sign and cannot supply a positive witness. Finding lambda uses a numerical heuristic only as a proposal, then exact integer verification. A negative relaxed oracle result is not a counterexample. The enumerator is only used for bounded word lengths that fit its integer masks.

For a fixed root weight of one the relaxation admits optional children and maximal edge weights when their subtree score is negative; the recursive minimizer produces an exact adverse vector for this relaxed tree cone. Candidate dual generation adds these adverse vectors. The stronger model does not replace the exact saturation constraints: they can independently strengthen each local minimum.

## Verified prefix certificates

One-row prefixes use the bit mask of forward incomparabilities from label zero, with range 2D-1. Each listed lambda is stored in the accompanying replay script. Both a Dinic-style constrained mincut and an independent Edmonds–Karp verifier reproduce the root bounds; seven are strictly positive.

| D | mask | orders in candidate groups | root minimum |
|---:|---:|---:|---:|
| 4 | 15 | 348 | 293 |
| 4 | 23 | 281 | 19 |
| 4 | 53 | 128 | 45 |
| 5 | 229 | 612 | 0 |
| 5 | 233 | 522 | 156 |
| 5 | 357 | 477 | 6 |
| 5 | 421 | 338 | 54 |
| 5 | 453 | 201 | 54 |

The numerical discovery tested 504 one-row masks (D=3,4,5), 325,884 candidate order columns, and the eight listed cases passed the exchange-tree certificate while the preceding independent-group search did not find a separator. This is a comparison of search procedures, not proof that the earlier relaxation admits a counterexample. A synthetic example with root coefficient +3, optional child −1 and ratio cap 2 has minimum +1; independent weights cannot certify this scalar inequality.

Independent tests: 1,320 finite random naturally labeled posets, 51,558 ideal parent exchanges (actual count ratio checked with exact big integers); 1,219 actual prefix cuts, 1,658 actual ideal groups and 4,926 orders checked for membership, forced closure, exchange ratios, and the weighted lower bound. The eight fixed certificates were independently replayed. Lean kernel checks the general arithmetic exchange and subtree contribution lemmas in TailExchange.lean; the poset-to-count construction, search enumeration and full conjecture are not end-to-end Lean formalized.

## Prior-art and limitations

Chan and Pak's survey (https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf, section 8.5) records related deletion correlation inequalities and combinatorial atlas techniques; those are not the tree certificate above. The insertion bound itself is elementary. Hosted literature research, not a completed direct Google novelty audit. No absolute priority claim, no proof of a new full degree class, no solution of the generalized infinite-limit problem.
