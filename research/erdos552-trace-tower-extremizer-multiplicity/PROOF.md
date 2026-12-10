# Unbounded multiplicity of exact C4-free extremizers at punctured orders

For any sufficiently large fixed power of two a, and each integer h ≥ 1, there is an explicit punctured order n_h with exactly determined extremal number ex(n_h,C4) and at least 2h+2 pairwise nonisomorphic extremal graphs. The lower bound on multiplicity grows as Ω(log log n_h). In particular, at least four graphs attain the doubly growing two-level puncture formula. Separately there are at least nine maximizers at the one-point inner puncture and at least three at the full inner deletion and each fixed offset 2–21, on a common infinite family.

The construction uses the published binary trace polarities of [Knuth](https://thesis.caltech.edu/2441/) in [Kantor's trace form](https://pages.uoregon.edu/kantor/PAPERS/Bent%2BspreadsFinal.pdf), not a new presemifield. The result concerns punctured orders, not just the full projective-plane orders in [Füredi's theorem](https://kam.mff.cuni.cz/~chvatal/Fur83).

## A uniform nonclassicality test

Let F/K be a finite field extension of characteristic two and odd degree d ≥ 3. Write T for the relative trace and use the product x*y = xy + (xT(y)+yT(x))². It defines the orthogonal translation polarities already checked [here](../erdos552-nondesarguesian-extremizers/PROOF.md). If |K| ≥ 4, or if |K| = 2 and d ≥ 5, the plane is non-Desarguesian, as follows.

Put M_m(x)=m*x and S_m=M_m M_1⁻¹. These maps are simultaneously conjugate to M_1⁻¹ M_m; the normalized slope maps commute in a Desarguesian plane by the coordinate normalization in the earlier proof. Take any nonzero y in W=ker T. The space of m in W with my in W has K-dimension at least d−2. The stated size hypotheses let us pick distinct nonzero m,n in that space. On W, M_1(z)=z+z² acts bijectively: it maps W to W and its only kernel elements in F are 0 and 1, with T(1)=1. Put u=M_1⁻¹(ny), v=M_1⁻¹(my), both in W. Then S_m S_n(M_1 y)=mu and S_n S_m(M_1 y)=nv, because multiplying two trace-zero elements uses ordinary field multiplication. If mu=nv then w=u/n=v/m, and the defining equations give w+n w²=y=w+m w². Hence w=0 and y=0, a contradiction.

In an odd-degree subfield tower, the restriction of the trace from the top field to a lower trace base agrees on any intermediate field with that intermediate field's trace: the upper degree contributes an odd factor. At or below the trace base the trace is identity, so the extra term vanishes and the product is classical. The coordinate polarity and the standard invariant subplane restrict to the same formulas at every level. This distinguishes the geometries without subfield congruence restrictions on the base exponent.

## Exact orders and edge counts by recursion

Fix a sufficiently large power of two a and let L=2h. Set q_i=a^(65^(L+1−i)) for 0 ≤ i ≤ L+1, so each upper field is of degree 65 over the next. Write N_q=q²+q+1, M_q=q(q+1)²/2 and F_q=(q³+q)/2. At even indices define n_L=N_(q_L), E_L=M_(q_L), and in descending order for even i < L put

    s_i = n_(i+2)
    r_i = N_(q_(i+1)) − s_i
    n_i = N_(q_i) − r_i
    E_i = M_(q_i) − r_i q_i + F_(q_(i+1)) − s_i q_(i+1) + E_(i+2).

For each of the outer polarity choices below, let H_L be the full standard order-q_L polarity graph. Construct H_i from the standard order-q_i polarity graph by deleting its order-q_(i+1) standard subplane except for the marked vertex set of H_(i+2) within it. Everything is a restriction of the same top polarity. The full-order terminal graph is extremal by Füredi. The [two-level exact puncture theorem](../erdos552-nested-punctured-subplane/PROOF.md) proves inductively that e(H_i)=E_i=ex(n_i,C4): its upper bound applies, and its equality construction applies since H_(i+2) is an exact extremizer. The recognition thresholds are uniform in h and i. Indeed s_i ≤ N_(q_(i+2)), r_i ≤ N_(q_(i+1)), so the two right-hand sides C(s_i+1)^32 and C'(r_i²+1)^16 are respectively O(q_(i+2)^64) and O(q_(i+1)^64), whereas the required orders are their 65th powers. One sufficiently large fixed a works at every level.

## The geometry sequence is a graph invariant

At a nonterminal even index i an isomorphism of H_i extends to its unique order-q_i orthogonal polarity completion, by the [unique-completion theorem](../erdos552-unique-polarity-completion/COMPLETION.md) with B=r_i: deleting r_i points loses at most r_i(q_i+1) ordinary edges. It therefore identifies the induced simple graph on the omitted set S_i. This is the order-q_(i+1) polarity graph minus its s_i marked vertices, again with edge floor M_(q_(i+1))−s_i(q_(i+1)+1). Apply unique completion at order q_(i+1), with B=s_i, to recover that plane and its marked missing set. Ordinary adjacency on that missing set is precisely H_(i+2). Both completion inequalities hold uniformly since r_i and s_i are at most quadratic in the next smaller order, and the outer-to-inner power is 65. At terminal index L the absolute loops of the full graph are determined from its degree-q_L vertices, which recovers its complete symmetric point-line incidence. This proves that the ordered tuple of projective-plane types at indices 0 through L is intrinsic to H_0.

Now use the classical polarity on the top field, or the binary trace polarity with trace base q_j for one j∈{1,…,L+1}. In the classical choice all entries are classical. In the trace choice exactly the entries i<j are nonclassical, by the uniform test. Thus the L+2 choices are pairwise nonisomorphic, all on the same n_h=n_0 and all attaining E_0. Since n_h is asymptotic to q_0² and q_0=a^(65^(2h+1)), this gives the claimed Ω(log log n_h) lower bound. This counts different explicit examples and does not give an upper bound on multiplicity.

## Fixed inner punctures

For b a sufficiently large power of four, p=b^65, q=p^65, use the classical polarity on the top field or the trace bases p and b. The outer/inner ordered types at (q,p) are (classical,classical), (nonclassical,classical), and (nonclassical,nonclassical). For the full deletion the marked inner graph is the full order-p polarity graph, and for offsets s=2,…,21 use the earlier maximizing subsets of the standard order-four subplane common to all choices. Both completions apply, so the three choices give pairwise distinct maximizers at each order.

For s=1, keep exactly one point of the standard order-p subplane. Its induced graph has zero edges regardless of whether the point is absolute, the nucleus, or a different nonabsolute point. Each of the three choices attains the exact bound. The inner reconstruction extends to one missing point: recover retained absolute loops using the triangle-free vertex test with p/2>1; the graph of uncovered pairs consists of a clique on the retained trace of the missing line and isolates. Its unique nontrivial component recovers the missing incidence column X. With retained incidence A, any row i with X_i=1 gives the missing self-incidence 1−(AX)_i. Thus the marked missing point and its polarity type are intrinsic, giving three distinct one-point punctures for each of the three outer/inner types, hence nine.

## Checks and limits

Run `node verify.js` and compare `REPLAY.log`. This checks 858 noncommuting slope witnesses in six literal field/base models and verifies the base product there. The exact extremal and multiplicity statements follow from the proofs and the linked geometric recognition results, not from enumeration of the large graphs. This is not an end-to-end Lean formalization, a full classification of extremizers, or a claim that all nearby orders have been solved.
