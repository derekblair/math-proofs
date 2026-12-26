# Mixed transfer spectra at the exact 2/3 threshold

**Result.** Even among 5-thin posets assembled from three fixed blocks, the set of two run lengths for which one fixed comparison is 1/3-balanced need not be semilinear. The obstacle already occurs with **commuting, symmetric, positive transfers having the same attracting message**. The critical comparison is nevertheless exactly computable in time polynomial in the bit lengths of the run lengths. These are comparison-level statements, not a counterexample to the 1/3–2/3 conjecture.

## 1. A nonunit commuting transfer realized by a poset

Use the two-port ordinal gluing described in [ExactFibonacciSigns.md](ExactFibonacciSigns.md): omit only the left output versus right input comparison at each boundary. Conditional on the internal linear extensions, the two marked elements can be swapped precisely when they are last and first at that boundary. Distinct marks within each block ensure simultaneous swaps are independent. The boundary matrix is W=[[1,1],[1,2]], and the local matrix D has rows indexed by whether the input is first and columns by whether the output is last. The outgoing mark probability is the second flag's mass divided by total mass.

The Fibonacci block F is a 2-chain with one isolated point, with chain endpoints marked. Write G for two chains A0<A1<A2<A3<A4 and B0<B1<B2, with A0<B2 and B0<A4 (and their transitive consequences), marked at A0,A4. Its exact flag matrix in order 00,01,10,11 is (6,14,14,20). Indeed each extension is a shuffle of five A's and three B's, excluding a shuffle that starts with all three B's or ends with all three B's. For 00 there are six internal shuffles after the two respective endpoint B's are fixed; for 01 and 10 the fifteen internal shuffles each lose one invalid corner; for 11 no exclusions occur and the count is twenty.

The resulting matrices are

    D_F W = [[1,2],[2,3]],
    D_G W = [[20,34],[34,54]].

To verify the coordinate convention, work in count coordinates (outgoing mass, total mass): if input mass and total are (p,z), the weighted contributions are multiplied by z for a false input and (z+p) for a true input. Thus the outgoing mass is D01*z+D11*(z+p) and the total is (D00+D01)*z+(D10+D11)*(z+p). Here D=[[s,t],[t,s+t]], so the count-coordinate matrix is [[s+t,s+2t],[s+2t,2s+3t]], **equal numerically** to DW. The same holds in reverse because D is symmetric. We use this count-coordinate derivation to fix the boundary convention.

Both maps have fixed points alpha=(sqrt(5)-1)/2 and beta=-(sqrt(5)+1)/2. Indeed every matrix [[a,b],[b,a+b]] acts by x -> (a*x+b)/(b*x+a+b), and its fixed-point equation is x²+x−1=0. It contracts toward alpha. Let H(x)=(x−alpha)/(x−beta). For this map H multiplies by the signed ratio of the other eigenvalue to the Perron eigenvalue; either factor the numerator and denominator at their fixed points or diagonalize. For F and G the multiplier is respectively −r and −s, with

    r = (sqrt(5)−2)/(sqrt(5)+2) = 9−4 sqrt(5),
    s = (17 sqrt(5)−37)/(17 sqrt(5)+37) = (1407−629 sqrt(5))/38.

Both lie in (0,1). G's primitive matrix, obtained by dividing by two, has trace 37 and determinant −19. In particular r is an algebraic unit, while s is not an algebraic integer: its quadratic trace is 1407/19. No positive power of s can be an algebraic integer, since then s would be integral over the ring of algebraic integers. It follows that log(r)/log(s) is irrational.

## 2. Exact irrational affine boundary

Use the six-element core C from [ExactFibonacciSigns.md](ExactFibonacciSigns.md), with predecessor masks [0,0,0,1,2,15], marks 1,4 and event 3 before 4. In F^m C G^n, let x,y be the two incoming mark probabilities. In coefficient order (1,x,y,xy) the total and event counts are proportional to Z=(42,15,12,3) and N=(27,7,12,3). The lower threshold 3N>Z always holds. The upper sign is the sign of E=(3N−2Z)/3=−1−3x+4y+xy.

Set u=H(x), v=H(y). Substitution and alpha+beta=−1 give the **exact** identity (so there is no higher-order error)

    E (1−u)(1−v) = sqrt(5) [(4+alpha) v − (3−alpha) u].

Both factors on the left are positive. The starting message is x=0 with H(0)=alpha/beta<0. Hence the comparison is balanced exactly when

    (4+alpha) (-s)^n >= (3−alpha) (-r)^m.

There is never equality. Set tau=(3−alpha)/(4+alpha)=(27−7sqrt(5))/22; its quadratic trace is 27/11. Both r and its inverse lie in Z[alpha]; s and its inverse lie in Z[alpha,1/19], as follows from the trace, norm one, and the displayed expressions (for example s=(389−629 alpha)/19). The trace of any element of the latter ring is in Z[1/19], so tau cannot be a product of integer powers of r,s even up to sign. The two opposite parity regions give constant answers; for even m,n one has exactly

    n <= (log(r)/log(s)) m + log(tau)/log(s).

In even coordinates (m,n)=(2i,2j), the asymptotic closed cone of scaled points of the balanced region has the irrational upper-edge slope log(r)/log(s). For any semilinear subset of N², that cone is a finite union of rational polyhedral cones: for each of its finitely many translates of finitely generated monoids, the translate disappears under scaling, and taking nonnegative real combinations of period vectors gives exactly all normalized limits (round scaled real coefficients for the converse). A finite union of such cones cannot have an irrational extreme slope. Presburger sets are closed under the even-coordinate pullback, so the original balanced region is not semilinear.

The maximum number of incomparable neighbors is five: in G the largest within-chain-crossing count is five and the only external incomparable incidences attach to the marked A endpoints, each already comparable to one B. F contributes at most three; inspection of C gives at most five including the boundary incidences. This does not contradict known existence of a balanced pair in 5-thin posets. In fact C's pair (0,1) is robust in this entire family, and G's (A2,B1) is another robust pair for every external message. What fails is an exact Presburger description of **all individual comparison signs**, even in a commuting-matrix extension of the Fibonacci proof. It does not rule out a different certification method for existence.

## 3. Exact signs on binary-compressed lengths without a semilinear description

For the displayed family, split parities, then compare n log(s)−m log(r)−log(tau) to zero. By [Matveev's lower bound for nonzero linear forms in fixed algebraic logarithms](https://doi.org/10.1070/IM2000v064n06ABEH000314), the magnitude of this nonzero form is at least (2+m+n)^(-C) for an effective fixed C after enlarging C to absorb constants. Evaluate the logarithms to O(log(2+m+n)) bits, including guard bits for multiplying by the lengths. Certified rounding decides the comparison without constructing the exponentially long counts in terms of the binary input. Ordinary certified fixed-algebraic square roots and logarithms at p bits take poly(p) bit time (range reduce to a bounded neighborhood of 1 and evaluate the convergent logarithm series with explicit remainder).

The same **point-query** complexity holds for a fixed rational bilinear two-sided core sign between independently repeated strictly positive 2x2 transfer matrices with rational entries and nondegenerate seeds, even if the left and right matrices do not commute. It also holds for each side using any fixed commuting finite set of such matrices with a common eigenbasis, the block multiplicities being given in binary. In the separate left and right cross-ratio coordinates a,b it suffices to sign A+B a+C b+D ab with fixed algebraic coefficients. Each coordinate is a fixed algebraic initial value times a signed product of fixed algebraic bases of magnitude strictly less than one. A zero multiplier reduces to a constant tail as soon as used, and a zero initial coordinate is also constant. In the other cases, absorb initial magnitudes and parities into coefficients; the magnitudes of a,b decay exponentially in their respective total lengths.

- If A≠0, sufficiently long lengths on both sides make A dominate. If one side is below the fixed cutoff, substitute its finitely many possibilities and reduce to deciding the sign of a two-term expression in the other monomial; apply the same logarithmic bound or an elementary constant cutoff. Similar direct domination or a single monomial applies if one of B,C vanishes.
- If A=0 and B,C are both nonzero, choose a fixed cutoff above which |Dab| is less than one fourth the larger absolute linear term. If the two linear terms have the same sign, or their magnitudes differ by a factor of more than two, that larger or common sign wins. The factor-of-two comparison itself is a fixed algebraic log comparison, with equality detected by the lower bound. In the remaining case, the two lengths are comparable up to fixed multiplicative constants and additive offsets (the decay rates of the finitely many bases are bounded above and away from zero in log scale). Therefore |Dab| relative to either linear term decays exponentially in the total length. The signed difference of the two opposing linear terms, relative to either one, is either zero or at least an effective inverse polynomial in the total length, by the logarithmic lower bound. After another effective fixed cutoff, the sign of the difference wins when nonzero; otherwise use sign(Dab), including zero. Below the cutoff use ordinary exact algebraic arithmetic.

The fixed cutoffs and mathematical constants can be very large. This is an exact decision for *given lengths and designated comparison* with fixed transfer data. No claim is made about finding some length whose entire poset lacks a balanced pair, about arbitrary noncommuting words, or about the conjecture itself.

## Checks and related work

Independent sparse whole-poset ideal counting verifies 36 literal glues. The replay also tests 22,801 comparisons against an independent exact Z[sqrt(5)] evaluation, 2,000 quadratic invariant steps and 4,488 near-boundary samples. Lean checks the local flag counts, commutation, signed norm identity, arithmetic trace remainder and the integer comparison identity. The irrational cone and logarithmic complexity arguments are written proofs, not end-to-end Lean.

Public sources checked Dec. 4: [Aires–Chan–Pak–Panova](https://arxiv.org/abs/2609.30888); [Chan–Pak, Linear extensions and continued fractions](https://doi.org/10.1016/j.ejc.2024.104018); [Felsner–Trotter on 5-thin posets](https://doi.org/10.1137/0405037); and Matveev above. Primary literature search found related transfer and continued-fraction methods, but no independent priority conclusion. Google browser initialization failed, so no live Google verification is claimed.
