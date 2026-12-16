# Identity-aware sharing for many compromised and unavailable domains

Let there be m administrative domains and N physical sites, with at most one slot per domain at a site. A physical failure removes all slots there; a domain failure removes only that domain's slots. An allowed exposure gets all slots of up to t domains and all slots at up to c physical sites. An authorized decoder must recover after up to d whole-domain outages and up to f additional site losses. Assume r=m−d−t≥1. The secret is nonconstant, and privacy is perfect.

**Exact topology criterion.** For each r-subset U of domains, at least c+f+1 distinct sites must have some slot in U. These conditions are necessary for arbitrary sharing and sufficient by an explicit linear construction using at most binom(m−1,r−1) field evaluations per domain slot. Arbitrary colocations are permitted. Independently imposing several outage profiles (d,f_d) gives the corresponding union of coverage tests for fixed (t,c); one sharing component per distinct test size suffices. This is a mathematical availability and information-theoretic result, not a post-quantum primitive, implementation, or active-protocol claim.

## Why exact physical coverage is necessary

Fix U and partition its complement into d absent domains and t exposed ones. If U meets at most c+f sites, erase at most f sites meeting U so the remaining U slots lie on at most c sites. An allowed exposure of the t whole domains and these sites contains the entire survivor transcript, contradicting perfect privacy. This argument uses the same positions, and needs no linearity or count-based assumption. A budget of fewer than d outages or t exposures does not require an extra test: pad either set by adding arbitrary domains and use monotonicity.

## One compound-code polynomial for every domain subset

Work over a field large enough for m distinct domain parameters and N distinct nonzero site parameters. Let E=F^m with its natural coordinate basis. Let L be the first t Vandermonde rows on the m domain parameters and H the next r rows. Write W=ker L. In the compound coordinate space F^binom(m,r), identify the coordinate indexed by U with the basis vector of the r-th exterior power of E. Pair it with its ordinary coordinate-dual basis. Set
```
J = annihilator of the r-th exterior power of W,
α_U = r×r determinant of H restricted to the columns in U.
```
The dimensions are dim(W)=m−t and dim(J)=binom(m,r)−binom(m−t,r). Choose a uniform degree-at-most-c polynomial P with P(0)=S. Choose a uniform vector polynomial R of degree at most c with independent coefficients in J. At site x, a domain i slot receives p_U(x) for every r-subset U containing i, where p(X)=α P(X)+R(X). Duplicate identical U-labelled evaluations across all slots of U at that site but use distinct labels for different U. The slot has binom(m−1,r−1) field elements, with no per-surviving-coalition duplication.

**Recovery.** Take any surviving set T of r+t domains after d whole losses. For every U⊆T of size r, at least c+1 distinct site evaluations survive by the coverage test, so interpolate p_U. The restriction of L to T has rank t; its kernel is W∩E_T of dimension r. Let v_T be a nonzero top exterior vector of this space, supported only on the r-subsets of T. Then R is annihilated by v_T, and α(v_T) is nonzero: the stacked (r+t)-by-(r+t) Vandermonde on T is invertible, so H restricts to an isomorphism from W∩E_T onto F^r. Taking the scalar product at zero and dividing by α(v_T) recovers S.

**Privacy.** Expose t domains G. The projection from W onto coordinates of E outside G is an isomorphism, because L restricted to G is invertible. Its exterior power is an isomorphism on the compound coordinates indexed by U disjoint from G. Consequently projection of J onto coordinates indexed by U meeting G is an isomorphism: a vector in J supported on the disjoint coordinates is zero, and the dimensions match. Thus the entire set of polynomials p_U with U meeting G is jointly uniform independently of P. Grant those whole polynomials to the adversary. At a site with parameter x, any other pad evaluation is a deterministic linear function of the granted values at x and the single scalar P(x), by the isomorphism on J. Therefore c acquired physical sites add at most c distinct evaluations of P, perfectly independent of its secret constant term. This also permits adaptively chosen exposure sites with the same budget, by fixed-path likelihood, and fewer than t exposed domains by extending G.

An elementary general-access construction repeats an additive split and one threshold gate per r-subset independently for each (m−d)-subset T. Standard AND/OR secret-sharing composition is [prior art](https://viterbi-web.usc.edu/~shanghua/teaching/Fall2014-476/BenalohLeichter.pdf). The compound code removes that coalition repetition: the coefficient polynomials are globally coupled, with a projection proof of privacy. No priority claim is made. The four-domain two-evaluation design is a more compressed special case, not a consequence of this general share-size bound.

## Nonlinear layout lower bound and exact symmetric attainers

For a site with s domain slots, let I_s=binom(m,r)−binom(m−s,r), with out-of-range binomials zero. The site contributes I_s to the sum of all r-set coverages. The increments I_(s+1)−I_s=binom(m−s−1,r−1) are nonincreasing. At fixed total M, if two site sizes differ by at least two, moving one slot from the larger size to the smaller cannot decrease the sum of I values. It follows that if M=aN+k, 0≤k<N, the sum is at most
```
(N−k) I_a + k I_(a+1).
```
If this is below binom(m,r)(c+f+1), no sharing scheme can work. When there is an integral uniform mixture consisting of all a-subsets with equal multiplicity and all (a+1)-subsets with equal multiplicity at the indicated counts, it makes every coverage equal to the average and meets this bound. Cap each roster separately; this symmetric mixture uses M/m slots per roster. Several values of d can be bounded in the same way by applying the same concavity to each r independently.

**Example with two compromised and two lost domains.** Take m=8, t=d=2, c=63 and 144 sites. Put four singletons in each domain and four double sites on each domain pair. There are 256 slots and 32 in each roster. Every 4-subset of domains meets 16 singleton sites and 88 double sites, for 104. This tolerates f=40 additional losses. The raw incidence requirement is exact: reducing M by one decreases the balanced incidence bound by 20, so M≥256 at f=40, and imposing the cap of 32 slots per domain makes f=41 impossible. The compound deployment of the sharing algebra uses 35 evaluations in a slot, versus 350 for the uncompressed per-surviving-coalition construction. This ratio is only field evaluations, not total bytes or speed.

## Checks and scope

Exact GF(257) controls for 2≤m≤9: 8,192 required Vandermonde minors, 62,468 kernel basis vectors built by Cramer's rule, and 23,344 compound projection minors (at m≤7). These are independent finite algebra calculations, not independent proof review or Lean verification. Optimal logical position counts do not imply optimal per-slot information rate; larger m, actual capsule/label costs, authenticated replies and computational adaptive reduction remain separate questions.
