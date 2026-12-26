# Exact regularity for noncommuting poset transfers with inverse-integer contractions

**Theorem.** Fix a finite alphabet of marked finite posets with two distinct ports as in [ExactFibonacciSigns.md](ExactFibonacciSigns.md), with omission of one port comparison at each boundary. Suppose their strictly positive two-state transfer matrices have a common positive **rational right Perron vector** r. They need not commute. Assume that each normalized second eigenvalue is zero or has a signed integer reciprocal. Use a fixed right terminal cap whose continuation vector lies on r. Then the words whose glued nonchain posets lack a 1/3-balanced pair form an effectively constructible **regular language**. The same holds for any finite list of local rational threshold comparisons, with strict, non-strict, and equality tests and prescribed Boolean conditions, and an independent regular constraint on the words. There is also a number-field extension and an explicit positive nonregularity example showing why a contraction bound alone cannot justify this approach.

This is a different hypothesis from [CommutingWordExactDecision.md](CommutingWordExactDecision.md): those matrices may have competing spectra and arbitrary fixed boundary vectors, but commute. The new theorem allows genuinely noncommuting poset-realized matrices and arbitrarily long words. It does not resolve all positive two-port words, let alone the unrestricted finite-poset conjecture.

## 1. From local two-sided counts to one affine coordinate

Use flag count matrices D_a and boundary weight W=[[1,1],[1,2]], with ordinary T_a=D_a W. The counting proof is the optional swap of adjacent marked endpoints, independent at each boundary once the internal orders are fixed. For any local event, replace D_a by its event counts, or replace W at a boundary with the appropriate event matrix. Thus the signed difference between an event count and a rational multiple of the total is of the form prefix row, fixed local matrix, suffix column. A boundary matrix can be inserted as W^(-1) times the event matrix immediately after an ordinary transfer. Everything in this calculation is exact.

With the right continuation vector proportional to r, every ordinary suffix column is a positive scalar multiple of r. Normalize each prefix row ell by ell r. Its nonnegative coordinates lie on a fixed compact line segment, naturally an interval [0,1], and the normalized coordinate z evolves by

    z -> q_a z+c_a

where q_a is the second eigenvalue of T_a divided by its positive Perron eigenvalue. This follows because the affine hyperplane ell r=1 is invariant under row multiplication by T_a/lambda_a; the restriction to its one-dimensional direction has the other eigenvalue. Entries and r are rational, so the constants are rational. Strict positivity makes the interval invariant and |q_a|<1. If q_a=0 this is a constant reset.

The sign of the local comparison is the sign of an affine function of z, with fixed coefficients depending on event type and threshold. In particular it reduces to a comparison of z with a fixed rational cutoff, or is constant. Changes in a fixed trailing cap may replace its column by a nonaligned *event* column, but this is still an affine prefix test at the end, not a variable right tail. A fixed leading cap is handled by its starting row and fixed tests at the beginning. The last letter is kept when a boundary's type depends on both neighbors. Comparable pairs never witness balance and there are no other cross-block incomparabilities. Whether a word is a chain is itself a finite-state test in this construction. Thus it suffices to construct an exact forward comparator for a finite cutoff list.

Alignment can also be guaranteed by a positively proportional rank-one reset at the end of the variable part, with arbitrary fixed data after it: absorb the reset and that fixed tail into the cap. Such an actual poset reset is the ordinal sum of a 3-antichain then a 2-antichain; mark an input in the first and an output in the second. The flag matrix [[4,4],[2,2]] gives transfer [[8,12],[4,6]], whose column space is r=(2,1), as in the examples below.

## 2. A finite exact threshold partition, not an approximate margin

For a finite family of rational affine contractions f_a(z)=q_a z+c_a with q_a inverse to a nonzero signed integer, take a positive common denominator M for the translations and thresholds. Starting with the thresholds inside [0,1], close the set under all nonconstant preimages

    t -> (t-c_a)/q_a

that stay inside [0,1]. Include 0,1. Every such threshold remains in (1/M) Z: reciprocal multiplication is signed integer multiplication. Therefore the closure is finite and computable. Constant maps impose no new preimages. There was no shared denominator assumption on the reciprocal integers themselves: they may differ, have different prime factors, and reverse orientation.

Partition [0,1] into the singleton cutpoints and the open intervals between adjacent cutpoints. Every f_a maps each cell entirely into one cell. Otherwise continuity would force a target threshold hit in the interior of a source interval, and its preimage would have been a cutpoint. An endpoint is itself a singleton, so touching equality cases are handled exactly. Compute transitions by evaluating one algebraic representative per cell, for example its midpoint. The product with the input regular language, local Boolean conditions and finite type memory is a finite automaton. In particular its emptiness is decidable and a shortest witness word can be recovered. This handles exact ties and arbitrarily small nonzero margins without Baker bounds.

For one fixed positive integral discount, related finite-state comparator constructions appear in [Bansal–Chaudhuri–Vardi](https://lmcs.episciences.org/9865). The poset application here uses alignment, varying positive or negative reciprocals and exact cell closure for all local comparisons, not a new claim about ordinary fixed-base normalization.

### Number-field variant

The same comparator proof works abstractly over a fixed real embedded number field K with algebraic translations and thresholds, provided each inverse nonzero slope alpha_a is an algebraic integer, is expanding at the chosen embedding, and has modulus strictly less than one at **every other field embedding**. The inverses can have different sizes and signs and need not be powers of a common element. Choose an integer M with all initial thresholds and translations in (1/M) O_K. Backward substitution preserves that fractional lattice. At the chosen embedding the state is clipped to the invariant real interval; at any other embedding the inverse recurrence is a contraction with bounded additive term. Uniform bounds in those coordinates follow by summing a geometric series with the maximum contraction less than one. Hence the retained states lie in a bounded subset of the Minkowski lattice and there are only finitely many. Algebraic comparison and closure give the same finite automaton, even with conjugate coordinates not real. This is a mixed-multiplier version of the bounded-conjugates principle used in [Pisot numeration](https://www.bgu.ac.il/en/researcher/daniel-berend/publications/317050087/) and related [periodic alternate bases](https://arxiv.org/abs/2202.03718). A generic family of rational matrices with an irrational shared eigenline need not realize noncommutation; the rational examples below directly exhibit it.

## 3. Concrete noncommuting poset examples and a critical threshold

Use predecessor masks and ports as follows (D rows and columns respectively indicate the input first and output last):

| Block | Predecessor masks | Ports | D | T=D W |
|---|---|---|---|---|
| A | 0,0,0,0,1,6,7 | 0,5 | [[176,68],[80,40]] | [[244,312],[120,160]] |
| B | 0,0,0,1,3,3,15 | 1,6 | [[52,54],[22,30]] | [[106,160],[52,82]] |
| C | 0,0,0,1,6,6,7 | 0,3 | [[104,36],[60,12]] | [[140,176],[72,84]] |

They share r=(2,1), with Perron eigenvalues 400,186,228 and second eigenvalues 4,2,−4. In particular A and C do not commute. Appending the 3-element antichain with any specified input port supplies continuation column (4,2), aligned with r. For z=ell_1/(2ell_0+ell_1) the normalized affine maps are respectively z/100+39/100, z/93+40/93, and −z/57+22/57.

For a comparison of the terminal antichain's marked input against one designated other element, the probability is (1+3z)/4. A's repeated map has the fixed point z=13/33 (probability 6/11); C's has z=11/29 (probability 31/58). With the ordinary initial row (1,1), the C suffix alternates around its critical threshold by a nonzero exponentially shrinking difference. The exact automaton handles this nonisolated cutpoint. The antichain also gives an immediate 1/3–2/3 witness in this particular fixture; the example demonstrates the arithmetic mechanism and real noncommutation, not a new challenging counterexample to the conjecture.

## 4. A nonregular comparator from a small fixed rational contraction

Let f_j(y)=(2y+j)/15 for j=0,...,13. These maps take [0,1] into [0,1] and their image intervals cover it. Start from y=1/2 and test the final y>=1/2. There are infinitely many distinct backward cutpoints reachable inside [0,1]: start at 1/2 and repeatedly choose an inverse y -> (15y−j)/2 staying in the interval, possible by coverage. If y has lowest-term denominator 2^k with odd numerator, the inverse has lowest-term denominator 2^(k+1), because 15 times an odd numerator minus j times the old denominator is odd. For each such cutpoint there is a suffix v whose comparison preimage is exactly that cutpoint.

The values reached by applying finite words to 1/2 are dense in [0,1]. Given a target, follow any backwards itinerary of length h inside the interval, then run the inverse itinerary forward from 1/2; it lands within (2/15)^h of the target. Therefore two distinct cutpoints give distinct **right quotients** of the comparison language, by choosing a prefix whose value lies strictly between them. A regular language has only finitely many right quotients, so the comparator here is nonregular. The construction concerns exact finite-word comparison, not an approximation or an infinite-word limit decision.

It persists in the same positive two-state matrix algebra, with nonnegative integer flag data. Conjugate the invariant coordinate into [3/5,61/100]; the maps become x -> (2/15)x+(780+j)/1500. The row-stochastic matrices, scaled by 1500, can be written

    T_j = [[720−j,780+j],[520−j,980+j]],
    D_j = T_j W^(-1) = [[660−3j,60+2j],[60−3j,460+2j]].

All entries are positive, the common vector is (1,1), and the scalar threshold becomes 121/200. These D_j are count-form matrices, **not asserted to come from actual poset blocks**. This isolates why small contraction and common positive eigenline alone do not imply that exact tests are regular. The same arithmetic proof uses maps (a*y+j)/b with 1<a<b coprime, j=0,...,b−a, choosing a prime divisor of a for the growing backward denominator; thus there is no universal threshold on how small the contraction must be to force regularity by itself.

## Checks and scope

The exact replay compares the finite threshold partition with raw integer matrix counts on 3,642 words, 1,523,528 local checks and 14,568 terminal comparisons, including 181 exact ties, plus 40 literal glued posets. It constructs 64 separating right quotients in the nonregularity fixture, and independently replays the number-field version using several different inverse multipliers in Q(sqrt(2)) across 9,841 words and 29,523 threshold checks. The rational fixture has 18 retained cutpoints and 35 cells; the quadratic fixture has 11 retained cutpoints. Lean checks the actual flag counts, common Perron identities and noncommutation, and local inverse arithmetic. The generalized decision and nonregularity proofs are written, not fully formalized. Primary literature consulted; actual Google browser initialization failed, so no priority claim is made. The unrestricted finite-poset conjecture remains open.
