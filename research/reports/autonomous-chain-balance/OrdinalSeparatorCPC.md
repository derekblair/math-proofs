# Ordinal separation, freely insertable middle, and multi-mark CPC

December 7, 2026. Written consequences of the independently reviewed rank-window likelihood-ratio theorems. These are exact classes of the nonlocal cross-product conjecture, with a structural reduction for its smallest counterexample and a barrier to a natural attempted closure operation. The full Brightwell–Felsner–Trotter CPC and the full 1/3–2/3 conjecture remain open; no priority claim.

For distinct marked labels x,y,z in a finite poset P, let F(k,l) count linear extensions with rank(y)-rank(x)=k>0 and rank(z)-rank(y)=l>0. The target is reverse TP2: F(k',l)F(k,l') >= F(k,l)F(k',l') for all k<k', l<l'. All infeasible counts are zero. Here nonlocal CPC means only positive gaps. The signed generalized cross-product conjecture (GCPC) is false on an infinite width-three family, as Chan–Pak–Panova, Theorem 1.6 and Proposition 7.2, show by swapping the first two markers so the first gap is negative. This does not refute the positive-gap restriction addressed here.

## 1. The ordinal separator theorem

Suppose P=A ⊕ Q is an ordinal sum (every A-label precedes every Q-label), with x in A and y,z in Q. Both blocks may be arbitrary finite posets and the first marker may have arbitrarily many possible ranks within A. Put a=|A|, W(r)=number of extensions of A with x at rank r, and C(i,l)=number of extensions of Q with y at rank i and z at rank i+l.

Linear extensions of an ordinal sum concatenate one extension of each factor, with no interleaving. Given y at Q-rank i and gap k, x must have A-rank a+i-k. Thus exactly

    F(k,l) = sum_i W(a+i-k) C(i,l).

Stanley's rank log-concavity theorem (Stanley 1981, Theorem 3.1) gives W(r)^2 >= W(r-1)W(r+1). Its positive support is an interval: move between two extensions by legal adjacent incomparable swaps; the rank of x changes by at most one per swap. Extending W by zeros, K(k,i)=W(a+i-k) is TP2 by the equal-sum middle-vs-extreme product inequality for log-concave sequences with interval support. The written and independently reviewed rank-gap MLR theorem (RankWindowLikelihoodRatio.md) gives C reverse TP2 including zeros, for arbitrary rank separation. The TP2/reverse-TP2 composition is reverse TP2 by the two-column Cauchy–Binet expansion. The finite-sum algebra, including arbitrary many columns and zeros, is kernel-certified in OrdinalCPC.lean (theorem compose). Therefore CPC holds for the marked triple.

By order duality, it also holds if x,y lie in A and z in Q. More than two ordinal factors are allowed: group them on either side of a separating cut. No assumption of bounded width, rank determinism, or special internal order is needed.

### Structural reduction after conditioning

Add x<y<z to P, taking transitive closure. If this creates a cycle all F entries are zero. Otherwise the positive-gap extension counts are unchanged, because every counted word already respects the new comparisons.

In any finite poset, the connected components of the incomparability graph are totally ordered as ordinal summands. To see this, a label outside a component is comparable to every member, and must have the same orientation relative to both ends of an incomparability edge (opposite orientations force those ends comparable). Propagate along the component; then apply the same reasoning in each other component. All cross-component comparisons have one uniform direction. Transitivity orders the components.

If x,y,z split across two or more of these components of the **conditioned** poset, the ordinal separator theorem resolves the triple. If they all lie in one component, the other ordinal components contribute only the positive multiplicative factor given by their extension counts; they leave all gaps inside the marked component unchanged. Removing those other components yields a strictly smaller poset when any exist. Hence:
- Every smallest counterexample to nonlocal CPC (and to adjacent CPC) has connected incomparability graph after conditioning on x<y<z.
- Every marked triple in an arbitrary poset reduces exactly to a triple in one conditioned incomparability component or is already resolved.

This is not a claim that the incomparability-connected class is resolved. The proof applies even when the original incomparability graph was connected but the new chain comparisons split it.

## 2. Freely insertable middle marker

Let Q=P without y. Assume that for every extension of Q with x before z, every insertion slot strictly between x and z is legal for y. A sufficient explicit condition is that every predecessor of y is at or below x, and every successor of y is at or above z (in P); for example, y may be isolated, or its only relations may be those inherited from x<y<z.

For old gap d=rank_Q(z)-rank_Q(x), inserting y between them increases their distance to d+1. For desired positive k,l there is exactly one possible insertion slot if d=k+l-1, and none otherwise. Therefore F(k,l)=D(k+l-1), where D(d) counts Q extensions with x-to-z gap d.

Kahn–Saks (1984, Theorem 2.5) proves D log-concave. On positive gaps its support is contiguous: add x<z (if feasible), then legal adjacent swaps connect all extensions and change the gap by at most one. Thus the anti-diagonal matrix D(k+l-1) is reverse TP2, by the same equal-sum middle/extreme product argument. This establishes exact CPC for this broad middle-insertion class without the rank-window MLR theorem. It does not require y's rank or x,z's ranks to be deterministic.

## 3. Generalization to jointly comparable downstream spacing vectors

Let Q have a distinguished y and arbitrarily many other marked labels z_1,...,z_d; write C(i,v) for extensions of Q with y at rank i and each z_j at relative rank v_j>0. Infeasible or noninjective assignments have count zero. By the independently reviewed written theorem in JointRankWindowLikelihoodRatio.md, the nonlocal joint rank theorem gives

    C(i',v) C(i,v') >= C(i,v) C(i',v')   if i<i', v<=v' componentwise.

The coordinates of v and v' need not have the same relative order, as long as both assignments are valid or are counted as zero. For an ordinal separator P=A⊕Q with x in A, the same exact W(a+i-k) kernel from section 1 gives F(k,v)=sum_i W(a+i-k)C(i,v). For each comparable v,v' the matrix composition proves the exact nonlocal inequality in k,k' and these vectors. This is an analogue of CPC between the first gap and a joint vector, not a claim of the entire multi-dimensional cross-product order.

The detached constant-window anchor class from DetachedAnchorCPC.md also generalizes. Insert x in a common slot interval [a,b] for all relevant Q words, attach arbitrary R below x and arbitrary S above one designated downstream marker w. Count only downstream vectors for which w is the last among the specified markers, unless S is empty (then no such restriction). With r=|R|, s=|S|, q=|Q|, the same bijection gives

    F(k,v)=e(R)e(S) sum_i K(k,i) C(i,v) H(i,v),
    K(k,i)=1[a-1<=i-k<=b-1] binom(i-k+r,r),
    H(i,v)=binom(q-i-v_w+s,s).

All new R labels are before x; all S labels are after every downstream mark, so all those offsets are unchanged. For a comparable pair v<=v', H is reverse TP2 in (i,v): the coordinate v_w is nondecreasing and the anti-diagonal binomial sequence is log-concave. If S is empty, H is simply 1 on feasible entries regardless of which mark is last. Multiplying C and H preserves the two-column reverse-TP2 property, and K is TP2 by the previous proof. Hence F(k',v)F(k,v')>=F(k,v)F(k',v') for every k<k' and comparable downstream vector pair. This proves the multi-marker detached-endpoint class including changed relative order where permitted.

## 4. An exact barrier to free, unmarked, independent shuffling

Do not confuse the interval padding operation (where the new labels must be between specified marks) with an independent isolated element that can be inserted anywhere. Let a,b count the labels strictly inside x..y and y..z, and let c count all outside labels before x or after z. Write f(a,b) at total degree n=a+b+c (n unmarked labels). Adding one isolated new label gives exactly

    g(a,b)=a f(a-1,b)+b f(a,b-1)+(n+2-a-b) f(a,b),

with negative-index or outside-simplex entries zero. Proof: for a given old word the inserted new label either lands in the first marked interval (a available slots), second (b), or one of the two exterior portions (n+2-a-b slots in total). These cases are disjoint.

Reverse TP2 plus log-concavity in all three lattice directions, even with all three coordinate projections reverse TP2, is **not enough** to prove closure of this free-insertion transform. The outside coordinate c is not itself a gap in a rotated marked triple, so these extra rotated inequalities are abstract assumptions, not known universal actual-poset properties. An exact positive-on-the-simplex degree-two abstract integer array (rows a=0,1,2 and columns b) is

    f = [[4,2,1],[6,3],[1]],

which passes all rotated nonlocal cross-products and directional LC tests, including zeros. The resulting row arrays of g are

    [[16,10,6,3],[22,14,7],[14,7],[3]].

At a=b=0 the target fails: 22*10=220 <16*14=224. OrdinalCPC.lean verifies all rotated CPC conditions, LC and failure via kernel reduction with no axioms. Exhausting all 1,024 naturally labeled order generators and 61,440 marked triples on five labels finds no actual poset count array proportional to this witness. It is an abstraction barrier only, not a CPC counterexample.

There is even a symbolic family f_M=[[M^2,M,1],[M^3,M^2],[1]] for integer M>=1. In each of the three pair-coordinate projections the only potentially nonzero 2x2 comparison has, respectively, products M^4=M^4, M^3=M^3, M^5>=M. The three positive length-three lattice lines are (M^2,M,1), (M^2,M^3,1), (1,M^2,1), all log-concave. The original support is the full degree-two triangular simplex, so every other comparison involving a zero direct product is automatic. At a=b=0 the new cross-product ratio is

    [(M^2+3M^3)(M^2+3M)]/[4M^2(M^3+2M^2+M)]
        = 1-(M-1)^2/[4(M+1)^2],

strictly below one for M>1 and tending to 3/4. The cross-product difference is M^3(M-1)^2, with a symbolic kernel-checked proof for M=m+1. Thus abstract multi-direction LC and all rotated CPC still permit a substantial gap after even one isolated insertion. Additional actual-poset consistency is needed; this gives no negative evidence against actual CPC.

## 5. Verification and sources

- ordinal-separator-cpc-replay.cjs: 2,500 arbitrary two-factor ordinal sums, 1,690 with variable x rank, 64,323 exact formula equalities, 431,038 nonlocal CPC comparisons (48,678 strict), 4,873 rank-LC checks.
- conditional-ordinal-cpc-replay.cjs: 2,400 freely insertable middle fixtures, 69,990 equalities and 48,314 minors; 1,410 feasible marked-order conditioned posets, 640 split triples (551 originally incomparability-connected), 55 same-component reductions, 33,464 count equalities and 8,886 split CPC minors; no failures.
- multi-endpoint-cpc-replay.cjs: 1,800 detached multi-marker fixtures, 600 constant-window cases; 6,054 nonzero-support formula equalities and 105,745 comparable-vector minors (10,975 strict, 10,080 changed-order), no failures.
- free-shuffle-cpc-barrier-replay.cjs: exact abstract witness, rotated pair CPC/LC, all 1,024 naturally labeled order generators at order five and all marked triples; no scaled realization.
- OrdinalCPC.lean: arbitrary finite TP2/reverse-TP2 composition (compose), exact abstract barrier, symbolic family cross-product failure. Lean 4.36.0. Arithmetic/finitary results kernel-checked; standard propext, Quot.sound, Classical.choice only. The structural and inherited MLR proofs are written, not end-to-end Lean. External peer review of these derived classes passed (see below).

Classical primary sources: Richard Stanley, Two Combinatorial Applications of the Aleksandrov–Fenchel Inequalities (1981), https://math.mit.edu/~rstan/pubs/pubfiles/48.pdf; Jeff Kahn and Michael Saks, Balancing poset extensions, Order 1 (1984), 113–126, DOI https://doi.org/10.1007/BF00565647; Brightwell, Felsner and Trotter (1995), original CPC https://trotter.math.gatech.edu/papers/97.pdf. The related modern result is Chan–Pak–Panova, On the cross-product conjecture for the number of linear extensions, https://arxiv.org/abs/2306.09240. These sources establish background and the cited classical LC results, not a priority claim for the above derived classes.

Independent written review at 3194429e (Quagmire, Board replies _46/_47): all four sections, count identities, determinant signs, structural reduction, and abstract symbolic family passed. Two independent Python batches: 600 + 1,200 ordinal fixtures; 600 + 1,114 freely insertable middle fixtures; 992 conditioned posets; 114,436 joint comparable-vector minors (27,636 changed-order), 173,093 composed minors; 300 actual isolated insertion checks, no failures. Inherited joint MLR was tested rather than re-proved in this audit. Signed GCPC distinction confirmed against original paper; review's 2,274,420 positive-gap checks of a limited published counterexample family found no positive-gap failures, not a general theorem. Wording clarifications incorporated. See DetachedMiddleSeparatorCPC.md for the subsequent disconnected-middle-separator extension.
