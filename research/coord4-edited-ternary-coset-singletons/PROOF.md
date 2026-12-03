# Faster structured instances of the one-edited ternary addition table

Let T be the ternary addition table with output alphabet {0,1,2,3}, except that input pair (0,0) outputs 3. Let A and B be sets of d-vectors over F_3, C a set over the output alphabet, each of size at most n. The question is whether T(a_j,b_j)=c_j for every coordinate for some (a,b,c) in A×B×C. Suppose B's affine hull U has at most K n points for a fixed constant K, and write H=|U\B|. There is a randomized one-sided algorithm with constant success probability on YES instances, in time O~(n^1.861 + nH) for d=O(log n). This improves O~(n^1.95) on the exact same coset restriction, and still obtains the new exponent when H≤n^.861. It does not solve arbitrary-list T.

The baseline and equivalence of four functional orbits to T are in Ruhollah Majdoddin, arXiv:2610.17420v1, Proposition 20.15(1),(3), https://arxiv.org/html/2610.17420v1#S20.SS5. The new ingredients are replacing a length-s witness scan by singleton selection and a binary-ID sketch, a sharper bounded-degree count, and subtracting affine-hull holes before decoding. A primary-source search found no stronger same-scope result; this is not an exhaustive priority assertion.

## Classes and local checks

Read symbols 0,1,2 in F_3 and define π(3)=0, with π fixing all other symbols. A pair (a,c) has unique possible b=π(c)-a. Its local relation is valid iff a_j≠0 for c_j=0, a_j=0 for c_j=3, and there is no extra condition for c_j=1 or 2.

Compute U=y+V by Gaussian elimination on differences from y∈B, and deduplicate all lists. An empty list is immediate NO. Write k=dim(V), Q=3^k≤Kn, and fix row basis G of V. Canonical reduction modulo V matches A and C into classes: a is in the class of r whose translate r+V contains a, and c is in the class of π(c)-y. A pair from different classes cannot have b in U. Within a class, a=r+αG for α∈F_3^k and π(c)-a is in U. Evaluate on the whole α domain, but answers and corrections only matter at actual a∈A.

## Fingerprint polynomial

For c in a class, let χ_j(α) indicate failure at j. It has degree at most 2 over F_3: if F_j is the forbidden set, write χ_j=∑_{v∈F_j}(1-(a_j-v)^2). The summands are disjoint point indicators. For each output batch Γ choose ℓ=ceil(log_3(12s)) independent uniform r_t∈F_3^d, using the same forms for every c in Γ. Put

    U_c(α) = ∏_{t=1}^ℓ [1-(∑_j r_{t,j} χ_j(α))^2].

U_c is 1 for a locally valid pair and is always either 0 or 1 on F_3^k. For a locally invalid pair the defect vector is nonzero, so each dot product is independent uniform and the probability that U_c=1 is 3^(-ℓ). The events for different c need not be independent. At a fixed a, by union bound the probability any locally invalid member of a batch of size ≤s has U_c(a)=1 is ≤1/12.

## Singleton extraction and correction

Choose s=ceil(n^δ), δ=139/1000. For a class with fewer than s outputs, test all (a,c) directly, including B membership. Otherwise cut its C-list into batches Γ of size at most s. For each batch and each sampling rate 1, 1/2, …, 2^(-ceil(log_2 s)), select batch members independently with that probability, independently of the r_t. Give each member its ID j∈{0,…,|Γ|−1}. Compute the coefficients and evaluate on F_3^k the polynomial sum of selected U_c, and the corresponding sums weighted by each bit of ID j. All sketch arithmetic is over F_3.

Before decoding, remove each contribution from a pair that is locally valid but has b∈U\B. Enumerate the H holes and every a∈A; each (a,b) produces exactly one actual output c=T(a,b). Keep the pair only if this exact symbol vector, not its projection π(c), occurs in C. The canonical reduction gives its precise evaluation location α. In each sketch where c was selected, subtract 1 from the total and the ID bits from the bit sums at the location of a. This subtraction is exact, since U_c(a)=1 deterministically for these locally valid pairs. If c,c' project to the same ternary vector, dictionaries and IDs still distinguish the actual outputs. The same algorithm applies to any fixed subrelation R_0\D in Proposition 20.15(3): compute the unique c from the sum equation, then exclude it only if it satisfies that local relation. Its local conditions are still allowed subsets of F_3 for each output, with the degree-two representation above.

For each actual a and each batch/scale, if total=1 and all bit sums are 0 or 1, decode the integer and test at most that one candidate. Require the decoded ID to be selected, recompute the full local relation, and verify b∈B. Otherwise do not test anything. False fingerprint positives and false singleton decodes cannot produce false YES; even a batch containing many such positives has at most one trial at each scale. There is no fallback scan.

Fix a true solution's a and its batch. Let t be the number of genuinely valid c in this batch for this a. If t=1 the rate 1 selects it. Otherwise a rate q with 1/(2t)<q≤1/t selects exactly one genuine c with probability t q (1-q)^(t-1)≥1/(2e). The independent fingerprint has no bad local false positive in this batch at this a with probability ≥11/12. On their intersection the corrected sketch is exactly the selected singleton. Hence success has an absolute positive lower bound and independent repetition amplifies it. NO inputs always reject; there is no assumption on how many holes occur in the solution batch.

## Time and model

Use exact operations over F_3 and O(log n)-bit word RAM words for indexing; sorting, elimination and lexicographic dictionaries suffice, so a fast hash table is not needed. With d≤c log n, factors polynomial in d and log n are suppressed. Classes and enumeration of Q≤Kn hull vectors cost O~(n).

Reduce by α_i^3=α_i. A monomial then has each exponent in {0,1,2} and total degree ≤D=4ℓ; multiply factors in sequence. At u=1/2 the number of monomials at any step is at most

    M ≤ u^(-D)(1+u+u²)^k
      ≤ O(n^[ (556/1000) log_3 2 + log_3(7/4) ]) < O(n^.861).

The strict exponent inequality follows from the integer comparison 7^1000 < 3^861 · 2^1444. Each factor has O(k^4+1) monomials, so the coefficients cost O~(M) per output. Summing coefficients into the bit sketches costs O~(nM). Evaluate each sketch by the tensor product of the 3×3 evaluation matrix for the basis 1,t,t², in O((k+1)Q) field operations. The total number of batches in large classes is at most 2n/s. The number of batch-a pairs is ≤2∑ |A_i||C_i|/s≤2n²/s. There are O(log² n) sketches per batch and O(log n) trials per batch-a pair, so both transforms and verification cost O~(n²/s). Small classes cost O~(ns). Enumeration of hole pairs and all corrections costs O~(nH). The resulting bound is O~(n^1.861+nH).

If an affine host U not containing B is provided, check pairs involving B\U directly, then use the algorithm on B∩U (whose affine hull is a subset of U). The overhead is O~(n|B△U|). This variant does not find a near-optimal host for arbitrary B.

The accompanying Python replay tests polynomial coefficients, tensor transforms, singleton extraction, projected-output aliases, negative controls, and explicit hole correction. It is not a performance benchmark or Lean verification.

## More general periodic hosts

Suppose instead that a host U is given as a union of q distinct cosets of one k-dimensional subspace V, Q=3^k, with qQ≤Kn. Define Δ=|B△U|. Test B\U against all a directly, using unique c=T(a,b). Partition A by affine cosets r+V. For each c and each host coset y+V, put c in the A class of π(c)−y, if that class contains any elements. For each c these classes are distinct, so an individual C_r has size at most n, but the summed incidence over all C_r is at most qn. Keep separately each class's batches. A pair in a common class constructed this way has its potential b in U. Exclusion uses actual (a,c) output checks for each hole a∈A,b∈U\B, and attaches the correction only to the unique class of a.

Set s=ceil(Q^.139) rather than ceil(n^.139). The same proof bounds M by O(Q^.861). Coefficients cost O~(qnQ^.861)≤O~(Kn²/Q^.139). There are O(qn/s) large batches and transforms cost O~((qn/s)Q)≤O~(Kn²/s). The batch-a pair count is at most 2∑ |A_r||C_r|/s≤2n²/s because each a belongs to one class and each C_r has at most n entries. Small classes cost O~(ns), bounded by O~(n²/s) for Q≤Kn. Removal of holes and testing of points outside the host cost O~(nΔ). The bound is therefore O~(n²/Q^.139+nΔ); in particular a polynomial-size fiber Q≥n^ε guarantees a uniform exponent saving of .139ε for exact unions.

### Recognizing unknown near-periodic input

The host itself need not be given under the following promise: B differs in at most H points (symmetric difference) from some unknown union U of cosets of an unknown V with |V|≥Q0, and H≤N/(8 max(1,d)), N=|B|. Assume the numeric bounds H,Q0 are supplied. In O~(n²/Q0) preprocessing discover a subspace W with |W|≥Q0, and an explicit union U' of W-cosets with |B△U'|≤2dH, with high probability. This leads to O~(n²/Q0^.139+nH), with only one-sided error in the original decision problem.

Sample O((N/Q0+1) log(2N)) independent ordered pairs from B. For the difference g of a pair, verify |B△(B+g)|≤2H by counting the intersection via the dictionary of B. Retain only verified g and take their F_3-span W. Every g∈V passes because U+g=U. Fix any hyperplane L<V. Among ordered pairs in U, exactly (2/3)|U||V| pairs have difference in V\L (for each first point the second can be any of 2|V|/3 points in the same coset). Discarding pairs with one endpoint in U\B loses at most 2H|V|, so at least |V|N/3 such pairs remain. Thus a sampled pair lands in V\L with probability at least |V|/(3N)≥Q0/(3N). There are fewer than |V|≤N+H hyperplanes; a union bound proves that the retained true V shifts span V with high probability. Verified false approximate periods, if any, only enlarge W.

Choose a basis of W from the retained vectors. Each w∈W is a sum of at most d of these vectors with signs ±1. Symmetric difference is a metric and translation invariant, so |B△(B+w)|≤2dH for all w∈W. In each W-coset of size Q, let b be its number of original B elements and put the whole coset into U' iff b>Q/2. Its contribution to |B△U'| is min(b,Q−b), no larger than the average shift discrepancy 2b(1−b/Q) on that coset. Summing gives |B△U'|≤2dH≤N/4. In particular U' is nonempty and has size O(n). Construct it by reducing B modulo W and counting the fibers; no unobserved empty coset needs to be enumerated. If discovery fails to reach Q0 the algorithm may reject, which preserves the one-sided guarantee. Every accepted witness is still checked on the original B.

Under an exact promise H=0, the same method recovers an invariant subspace of the actual period subgroup. Alternatively fix b0∈B, sample b, and take verified shifts b−b0; conditioning on membership in the period subgroup yields the uniform law on that subgroup. The replay includes exact and perturbed union cases.
