# A fourth-moment exclusion for height-six families with all two-element deletions

Let F be a nonempty finite union-closed family of nonempty sets, with maximum U of size n and inclusion height at most six. If U−{x,y} belongs to F for every pair of distinct x,y, then some coordinate lies in strictly more than half the members. Thus this branch is excluded without assuming minimality of a hypothetical counterexample.

More generally, let W⊆U have size r≥7 with U−{x,y} in F for all distinct x,y of W. If no coordinate has a strict majority, then

    8(r−2)(r−4)(r−6) ≤ 27(r−3)(n−3) + 2(n−2)^3.         (1)

Consequently the graph whose edges are exact two-element deletions has clique number at most 4^{−1/3} n+O(1) in a counterexample, with 4^{−1/3}≈0.62996. The proof is a fourth-moment variation of the cited height-five full-pair method. It leaves families with missing pair deletions in scope for height-six research. [Height-five full-pair argument, §6](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

## Shallow members and fourth moment lower bound

Write G={U−A : A∈F}. It is closed under intersections, contains the empty set, and does not contain U. Every closed subset of W of size ≤2 is present. The singletons in W are obtained by intersecting exact pairs. Let |G|=2t, with t allowed to be a half-integer. Assuming no strict majority in F, every coordinate appears in at least t members of G.

The shallow members are the specified empty set, r singletons and binom(r,2) pairs inside W. Their number is S=1+r+binom(r,2). A given x∈W belongs to r of them, leaving 1+binom(r,2) shallow members avoiding x. Thus in F the corresponding sets alone imply t≥1+binom(r,2). Put A=binom(r−1,2), y=t−1−binom(r,2)≥0, D=2t−S=A+2y. The remaining D deep members have total W-size at least r(t−r)=r(A+y). Their mean W-size is at least a=r(A+y)/(A+2y), with a≥r/2.

Let M count incidences (deep member X, four-set Q⊆X∩W). The continuous extension of binom(s,4) given by 0 on [0,3] and s(s−1)(s−2)(s−3)/24 thereafter is convex and nondecreasing on the full range. The second derivative of the polynomial is positive on [3,∞), and its first derivative jumps upward at 3. Jensen gives

    M ≥ D a(a−1)(a−2)(a−3)/24
      ≥ D a^4 (1−2/r)(1−4/r)(1−6/r)/24.

With z=y/A≥0, D a^4=A r^4 (1+z)^4/(1+2z)^3 ≥ (16/27) A r^4. The algebraic identity giving the last bound is

    27(1+z)^4 − 16(1+2z)^3 = (z−1)^2(27z²+34z+11).

Since binom(r,3)/4=rA/12, the lower bound after dividing by binom(r,3)/4 is (8/27)(r−2)(r−4)(r−6).

## Rank-three blocks and fourth moment upper bound

The rank of P∈G is the maximum length in strict inclusions of a chain from the empty set to P. Any triple in W contained in a G-member has a smallest closed set containing it, given by intersecting all its containers. This closure has rank at least three, by the known singleton and pair under the triple. Consequently every triple contained in a rank-three closed set P must have closure equal to P. A proper contained closure would raise rank. Thus rank-three closed sets pack triples of W:

    ∑_{P of rank 3} binom(|P∩W|,3) ≤ binom(r,3).

The same argument shows any four-set Q⊆P∩W has closure P. Conversely, a Q whose closure has rank three is in this class. If Q has no container it contributes zero. Otherwise if its closure has rank at least four then the principal up-set of that closure in G has height at most two, by concatenating chains at the closure. On complementation, this is a union-closed principal downset on at most n−4 coordinates, and it has at most n−3 members. The bound follows because the complements of the proper members inside its maximum are nonempty and disjoint.

For a rank-three closure P, its principal up-set has height at most three. The height-three bound for a union-closed family with maximum on m points is B(m)=1+m+binom(m,2). Apply it after complementation with m=n−|P|. Put k=|P∩W|, then the number of G-members above P is at most B(n−k). Here n−k≥1. [Height-three size bound, Lemma 4.1](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

All four-set incidences already belong to deep members. Therefore

    M ≤ binom(r,4)(n−3) + ∑_{P of rank 3, k≥4} binom(k,4) B(n−k)
      ≤ binom(r,3)/4 * [(r−3)(n−3)+ max_{4≤k<n}(k−3)B(n−k)].

For m≥1, B(m)≤(m+1)^2/2. Write x=k−3 and L=n−2. Then (k−3)B(n−k)≤x(L−x)^2/2≤2L³/27. The second inequality follows from

    4L³−27x(L−x)^2 = (L−3x)^2(4L−3x) ≥ 0  for 0≤x≤L.

Combining the upper and lower bound yields (1). The asymptotic clique result follows by expanding (1), since r≤n makes the quadratic remainder uniform. The inequality bounds r³ above by n³/4+O(n²).

## Eliminate the full-pair branch

With r=n≥13, moving the right side of (1) to the left gives a positive polynomial. For s=n−13 it equals 6s³+123s²+646s+182. For n≤12, apply the published computer-assisted twelve-element theorem to F with the empty set adjoined. The abundance of at least (|F|+1)/2 in the augmented family gives a strict majority in F. The proof's large-ground-set argument is elementary and uses the height-three size lemma. The complete all-n result uses the published small-universe theorem as a dependency. [Vučković and Živković, The 12-Element Case of Frankl’s Conjecture](https://ipsitransactions.org/journals/papers/tir/2017jan/fullPaper.pdf)

## Replay and scope

The replay in frankl-height-six-full-pairs-replay.js tested the local rank and moment bounds on 1,200 independently constructed intersection-closed families with a designated full-pair clique. The cases included 906 rank-three blocks containing at least four clique points, 13,453 rank-three quadruple fibers and 10,857 quadruple fibers of higher rank. It also checked 59,964 exact integer polynomial identity instances. The replay validates local finite checks. The proof above is a written proof, with full Lean and live Google priority review outstanding.

## Self-contained replacement for the external twelve-element dependency (arithmetic verification)
For r=n, every depth≥3 complement has size s in {3,…,n−1}; write its count x_s, with 0≤x_s≤binom(n,s). The total m is 1+n+binom(n,2)+Σ x_s and at least 2(1+binom(n,2)). Each coordinate appears in at least ceil(m/2) complements, and the shallow volume is exactly n². Thus Σ s x_s≥n ceil(m/2)−n². Refine the quadruple upper by charging only excess over the uniform rank≥4 capacity baseline: upper bound = binom(n,4)(n−3) + binom(n,3)·max(0,max_{4≤k<n}[(k−3)/4·(B(n−k)−(n−3))]). This follows by writing actual rank-three quadruple contribution as baseline plus excess; each quadruple closure is unique, so their baseline is not counted twice. For n=3,…,12 the floors of this upper are respectively 0,1,10,50,166,434,966,2010,3795,6655. The integer constraints Σ binom(s,4)x_s ≤ that floor give a contradiction via Lean omega for every n=3,…,12. At n=7 the only surviving profile has all 35 quadruples but no triple; intersection closure gives x₄=35→x₃≥1, and this additional implication is included in the Lean audit. For n=1 the only family is the singleton universe; n=2 the full-pair assumption would include the empty complement-of-universe member of F, prohibited. This removes the external 12-element computational result from the written full-pair theorem. The Lean file mechanically checks the integer certificates, not the global poset, counting, or Jensen reductions. Lean 4.34.1 reports only propext and Quot.sound for the ten small-case lemmas, no sorry and no native_decide.

A separate Lean companion frankl-height-six-full-pairs-large-arithmetic.lean now checks the two normalized scalar inequalities and large n ≥13 strict arithmetic contradiction, with the standard three axioms. The global combinatorial argument and finite coefficient extraction remain paper. The general side lemma frankl-vc-height-sauer-shelah.lean proves the full union-closed height-h size bound Σ_{i<h} choose(n,i): explicitly lift the shattered Boolean lattice with a fixed empty-trace seed and unions of singleton-trace preimages, embed a chain, then apply mathlib's Pajor/Sauer–Shelah counting. Kernel used only standard three axioms.
