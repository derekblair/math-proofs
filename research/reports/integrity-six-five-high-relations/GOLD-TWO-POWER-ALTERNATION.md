# An alternation theorem for two algebraic power coordinates

2026-12-03. [Two-power feasibility](GOLD-TWO-POWER-DECISION.md) decides whether a real-algebraic semialgebraic relation R contains any pair (ρ^m,σ^n), where 0<ρ,σ<1 are algebraic and m,n≥0. The same two-coordinate restriction allows exact alternation:

    for every m≥0, does there exist n≥0 with R(ρ^m,σ^n)?

The decision returns a bad m if one exists. It can distinguish finitely many bad m from infinitely many; in the finite case it computes all of them. Interchanging coordinates or complementing R also decides the other separated existential/universal patterns. This still has just one independent exponent per base, not an arbitrary-variable two-powers theory.

## Reduction to tails of logarithmic strips

If the bases are multiplicatively dependent, the preceding common-base sign reduction gives a Presburger relation on (m,n), and ordinary quantifier elimination suffices.

Otherwise use the effective cutoffs and actual sign cells in the two-power proof. For low m, decide each entire n-fiber by exact univariate root and zero checks. For every fixed small n, membership stabilizes for all sufficiently large m, again by univariate root isolation. Enlarge the m cutoff to cover this stabilization. If one such n is eventually always accepted, every large m succeeds. Also list the finitely many possible exact monomial equality pairs in the large rectangle using the relation lattice. These give only finitely many exceptional m to recheck as full fibers. They may add successful witnesses not counted by the open bands.

Off the equality cases at large indices, membership in each open band is fixed. Put α=logρ/logσ>0, irrational. Convert a monomial y=kx^r to the line n=rαm+log(k)/logσ. If any accepted band has distinct slopes or is one-sided, each sufficiently large m has some n in it. For different slopes the open interval's length grows linearly and its lower endpoint grows, so its eventual width exceeds two and it is above the small n cutoff. The same conclusion holds for the lower one-sided band by taking a positive slope strictly below its boundary slope, and for the upper band by taking one above. Effective bounds follow by rational enclosures of the actual algebraic logarithms (and explicit strict inequalities between the rational exponents). Otherwise all accepted bands are open intervals

    r_i α m + a_i < n < r_i α m + b_i

where each r_i is positive rational, a_i=log(k_a)/logσ and b_i=log(k_b)/logσ with positive algebraic k's and a_i<b_i. For these intervals too, increase the m cutoff so the entire interval lies above the n cutoff. There can be no unlisted successful low n, since those were handled separately.

## Circle coverage and the exact boundary exceptions

Take a common denominator D of all r_i and set p_i=Dr_i. For z={mα/D}, the i-th interval contains an integer exactly if there is some j∈Z with

    j−b_i < p_i z < j−a_i.

This is a finite union of open arcs on the circle, since z in [0,1) bounds the needed integers j. Let U be the union over all accepted intervals. All interval endpoints in the [0,1] representation have the form (j−log k/logσ)/p, or are 0 or 1. Compare and order them exactly: multiply by the positive integer denominators, then exponentiate with σ, which reverses strict order. The comparison becomes one between positive algebraic products. This also computes bounds on possible j by integer search with exact power comparisons, and retains whether a given endpoint is actually covered by a different interval.

If the complement of U contains an interval, irrational rotation visits it infinitely often, producing infinitely many bad m. The finitely many low fibers and monomial repairs cannot change that. An explicit bad m can be found by enumerating and checking exact fibers. If U's complement has no interval, it is a finite set of points (possibly empty). For each missing point z0 test whether mα/D=z0+q for an integer q and an eligible m. For endpoints of the given form, clearing pD in this equation gives an exact multiplicative relation

    ρ^(pm) · k^D · σ^(−D(j+pq)) = 1.

Compute its integer relation lattice and impose the displayed linear restrictions, including m≥cutoff. If z0=0, use k=1,j=0,p=1. There is at most one m per point by independence. Recheck each such fiber to account for exact curve exceptions or other separately tracked slices. Together with the already tested low fibers this is the complete finite bad set. This procedure handles open endpoints directly; no approximation of the irrational phase is used in a decision.

## Example, scope and replay

For ρ=1/2,σ=1/3 let α=log2/log3. The open interval αm<n<αm+1 hits every m>0, but not m=0. More generally αm+p−jα<n<αm+p−jα+1 misses exactly m=j in the eventual regime; p may be chosen to keep the whole interval positive. Its two algebraic monomial boundaries differ by a factor σ. Replacing the width 1 by α instead yields an uncovered arc with infinitely many misses. These distinguish an actual miss at a single visited irrational endpoint from an unvisited endpoint and from a persistent open gap.

As a poset application, consider a fixed marked cap between two independent periodic tails. R may assert that some strategy in a fixed finite list works. The alternation test decides whether every left length has at least one compatible right length. It does not allow a third independent exponent or query positions moving freely in both tails. The closed-form predicates and general algorithm are written, not an implementation of CAD, Matveev or lattice computation, and are not Lean-verified.

Run node check-two-power-alternation.js. With exact comparisons of A log2+B log3 via integer powers, it checks 29,120 arithmetic fiber-versus-arc decisions over 260 generated lists and exact open-gap/singleton boundary cases (including m=72). The floating estimate in the replay only seeds an exact corrected integer floor; it does not decide any comparison. No priority claim.
