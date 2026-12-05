# Uniform mixed-population obstruction to exact product-star covers

This is an obstruction to a specific proposed route from product-star acceptance-probability algorithms to exact counting for unrestricted polynomial-size THR∘THR. It is **not** a lower bound on the complexity of #SAT or on circuits computing any Boolean function.

## Prior art and target distinction

Chen–Tal–Wang's primary preprint, ECCC TR26-039 (https://eccc.weizmann.ac.il/report/2026/039/), obtains a circuit lower bound via a nontrivial acceptance-probability estimator. Dev Nag's ECCC TR26-167 revision (https://eccc.weizmann.ac.il/report/2026/167/) changes the cost accounting from gates to wires; the public author response credits Chen–Tal–Wang and identifies the Hamming-code-star extension https://zenodo.org/records/22774131. The later November 2 near-quartic SYM∘THR preprint and its source (https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex, sections 2–4, especially lemma meanpop and the certified counting theorem) are stronger relevant prior art. Its witness-based algorithm returns a certified approximation radius, not an exact acceptance count. Its mean-population estimate is for a **point** in a star cell, not the number of gates that are nonadditive somewhere in an entire cell. No claim is made here against that estimator or its stated lower bound. Goldreich's public ECCC criticism and the author's explicit correction matter for attribution. The source mapping formalization of cited inputs is not an independent verification of those external results.

For any threshold gate (g), center (c), and disjoint bit-flip masks (u,v), write
[
 \Delta_g(c,u,v)=g(c\oplus u\oplus v)-g(c\oplus u)-g(c\oplus v)+g(c),\quad
 P(c,u,v)=\sum_g |\Delta_g(c,u,v)|.
]
A possible exact-count extension is to choose or weight many product-star partitions, retain only points whose mixed population is at most (q), and count those good points exactly. The obstruction below applies even if partitions and weights are input-adaptive and signed, as long as the method uses the specified gate bank and only low-population points from star cells.

## Explicit exact population formula

For every (t)-subset (A) of the (n) coordinates, use all (2^t) distinct signed conjunctions on (A), each a threshold gate with weights ±1; output one exactly when all its literals match. Let (U,V) be the disjoint supports of (u,v). If (A) misses either support, two pairs of corners coincide on (A) and every gate's residual is zero. If (A) meets both, the four corner restrictions on (A) are all distinct. Exactly four gates have |Δ|=1, and the others have Δ=0, independently of the center. Hence
[
 P = 4\left[{n\choose t}-{n-|U|\choose t}-{n-|V|\choose t}+{n-|U|-|V|\choose t}\right].
]
In particular every nondegenerate split (both supports nonempty) has (P\ge4{n-2\choose t-2}), since all rosters containing one fixed pair (p\in U,q\in V) contribute. The mean-population upper bound in the cited preprint is consistent with this example. The full signed bank has a constant unweighted score because each roster's signed terms sum to one, so this first example alone could be simplified away.

## One sign per roster, no linear redundancy

For each four-subset choose a single signed conjunction independently and uniformly among its 16 sign patterns. The resulting (m={n\choose4}) gate functions are linearly independent, even modulo constants: in their Boolean multilinear polynomial expansions every degree-four leading monomial is nonzero and has a distinct roster. Thus no nontrivial linear combination cancels all the leading monomials.

Fix an arbitrary terminal point (x=c\oplus u\oplus v) and nonempty disjoint (U,V) with total size at most (n/4). For every roster consisting of exactly one coordinate from each support and two coordinates outside (U\cup V), the gate is mixed iff its other two literal values agree with (x). This occurs with probability (1/4), independently across different rosters. Let
[
 N=|U||V|{n-|U|-|V|\choose2}\ge |U||V|n^2/4 \quad(n\ge12).
]
The contribution from these rosters is Binomial(N,1/4), even for an arbitrary point and arbitrary choice of left/right supports. The standard multiplicative Chernoff lower-tail bound gives failure probability at most (\exp(-N/32)\) for achieving (N/8). There are at most (6^n) triples (terminal point, disjoint support pair). For (n\ge256), (6^n\exp(-n^2/128)<1). By a union bound, **one fixed bank of exactly \({n\choose4}\) distinct, linearly independent four-literal threshold gates satisfies simultaneously for every point and every nondegenerate pair of disjoint flip supports of total size at most (n/4)**:
[
             P(c,u,v)\ge |U||V| n^2/32 .
]
This is an existence proof, not a polynomial-time construction of the bank. The same proof works for fixed (t\ge4) with one sign per (t)-subset, giving (P\ge |U||V|{n-|U|-|V|\choose t-2}/2^{t-1}\) for sufficiently large (n). Input and gate bank sizes are polynomial at each fixed (t). If desired, arbitrary nonzero powers-of-two top weights can prevent cancellation in the raw signed residual at any individual point: the largest nonzero power exceeds the sum of smaller ones. This does not make the Boolean output hard or exclude alternate circuit representations. The top weights have polynomial bit length.

The property holds across **all** block choices, cell centers, and translated star partitions at once. Changing partitions cannot make a point with both nonempty flip supports pass a population threshold below (n^2/32).

## Exact cover budget and tight low-threshold barrier

A product-star cell has left and right patterns of cardinalities (L,R), each including the zero-flip choice. The left/right supports are disjoint, and every pattern pair is a distinct cube point. When the threshold (q<n^2/32) and at most (n/4) coordinates are flipped, every low-population point is on a coordinate axis of this rectangle, so there are at most (L+R-1) such points per cell. Assume an arbitrary finite collection of cells with point-dependent, possibly signed weights on retained good points satisfies the pointwise identity \(\sum_{\mathrm{cells}}w_{\mathrm{cell},x}=1\) at every cube point. Each point must occur in at least one retained support; therefore at least
[
               \frac{2^n}{L+R-1}
]
cells are needed when these cardinalities are fixed. The original disjoint full-cell partition has (2^n/(LR)) cells, so exact low-population coverage costs at least a factor (LR/(L+R-1)\), approximately one whole side. This support argument does not require nonnegative weights or a fixed partition. It applies to modifications of the specified low-population approach, not arbitrary oracle or shared computations. It is sharp up to a factor at most two for equal sides: fix each left assignment in turn and partition the right side into stars, using only the (u=0) axis. This gives (2^n/R) retained cells, each with exactly (R) good points, independent of any signed weights.

For balanced cells of (r=2h) blocks, each of length (b), let (a,d\in[0,h]) be the number of flipped blocks on each side. By the uniform bank result, any retained point satisfies (ad\le 32q/n^2=:Q\). The number of retained points is bounded by
[
 \sum_{0\le a,d\le h: ad\le Q}{h\choose a}{h\choose d}b^{a+d}
 \le 2^{2h} b^{h+\min(h,\lfloor Q/h\rfloor)} .
]
The inequality follows from (h(a+d)\le h^2+ad\), or equivalently ((h-a)(h-d)\ge0\). Thus for (Q=o(h^2)) and (b\to\infty), an exact cover by low-population supports needs at least ((b+1)^{h-o(h)}\) times the original number of full cells (when the chosen parameters differ by constant factors, use the explicit bound). This quantifies the loss of two-sided batching under population cutoffs even above the degenerate threshold. **There is no general exact #SAT speedup from selecting a set of low-population translated partitions alone.** This sentence means the particular small-cover guarantee is false; it does not assert a lower bound against computations that exploit structured high-population residuals, avoid explicit cells, change the circuit representation, or reuse results across cells.

## Verification and next direction

* Exact literal replay of the first formula on all disjoint supports and terminal points for (n\le5), all (2\le t\le n): 35,460 instances. Another 1,600 cases up to (n=9); 3,160,208 literal gate residual evaluations combined.
* One-sign synthetic deterministic seed 9137 gives 1,001 gates on (n=14) (one per four-roster). For every fixed pair (p,q), every assignment outside the pair, and removal of up to one further coordinate, at least one remaining roster matches the two unchanged literal values. The checker verifies all 372,736 pair/assignment cases; before removal minimum 3. Also 1,857 direct mixed-residual evaluations of complete one-sign bank on sampled nondegenerate disjoint patterns of total size ≤3. For (n=16), seed 9137 gives 1,820 gates; exhaustive 1,966,080 pair/assignment cases, min 4 before removing up to two further coordinates, min 1 after. These are small finite corroborations, not the asymptotic existence proof.
* The arithmetic for the balanced support budget is checked on 1,495 parameter triples. Lean kernel-checked nine generic local facts (four distinct corners, zero when one side is absent, signed pair mixed, list-size bound and two-side product budget); no sorry or native_decide. The Chernoff probability, all-roster enumeration and complete asymptotic theorem are written, not end-to-end Lean.
* Hosted prior-art searches Dec 5 recovered the above primary papers, not an identical all-point population/cover obstruction. Actual Google is unavailable from the connected browser, and priority is not established.

What this changes: the next exact-count route must exploit structure of **large** residual populations, not assume a partition lottery removes them. The one-sign bank itself has a degree-four multilinear raw score, so a sensible direction is to reduce high-overlap gate populations to compressed polynomial/low-dimensional interface descriptions when possible, and obtain a provable alternative for unstructured overlaps. The unrestricted THR∘THR #SAT problem and resulting superpolynomial circuit lower bounds remain open.

## Same-n compiler from arbitrary polynomial-size threshold circuits

The preceding hard bank need not represent the underlying computational task. Let an arbitrary integer-parameter THR∘THR circuit on (n) inputs have at most (n^K) bottom gates, score (s(x)), threshold (t_0). Choose a fixed integer (t>K+2), at least four, and a one-sign bank of all (t)-rosters satisfying the uniform population bound proved above. In the vector space of real functions on the cube, let (V) be the span of the original bottom gates and constant 1. The bank functions are linearly independent by their distinct degree-(t) leading monomials. The dimension formula for the projection to the quotient by (V) shows there is a bank subset (B') linearly independent modulo (V), obtained by deleting at most (dim V\le n^K+1) bank functions. This is an existence argument; exhaustive truth-table rank selection is not claimed efficient.

The mixed population of the remaining bank at every pair of nonempty disjoint flip supports of total size (le n/4) falls by at most one per deleted gate. Thus it remains (Omega_t(|U||V|n^{t-2})) for sufficiently large (n), since (t-2>K). It is not removable by duplicate-gate or linear-dependence elimination against the original bottom span. Any alternate semantic re-encoding of the circuit is outside this argument.

Let (B(x)=\sum_{g\in B'}g(x)) and (M=|B'|+1). Replace the original top comparison by

    M s(x) + B(x) >= M t0 .

Because (s,t_0) are integers and (0\le B(x)<M), this comparison holds iff (s(x)\ge t_0), including equality. It uses the same input variables and only polynomially many additional gates and bits. Hence **every polynomial-size THR∘THR Boolean function admits a same-input polynomial-size representation with a uniform pointwise high-population obstruction to all translated product-star partitions, and with all added gate functions independent modulo the original span**. The output is unchanged, and exact satisfying-assignment counts are preserved bijectively. This illustrates the representational nature of the obstruction: a universal claim about low population on every literal input circuit, even after removing linearly dependent additions, fails. A semantic algorithm could detect the scale separation in this compiler or use another representation; no computational hardness follows from this construction.

Margin preservation is kernel-checked in StarPopulationPadding.lean. Independent exact rational-basis replay (fraction-free pivot elimination on the literal truth table, reversed-order rank recheck) on 36 circuits with deliberately duplicated original gates and one bank gate already in the original span: 1,440 bank candidates, 36 discarded, 5,376 exact output/margin comparisons, 7,200 sampled pointwise population-loss checks. The quotient dimension and asymptotic uniform population proofs remain written rather than end-to-end Lean.
