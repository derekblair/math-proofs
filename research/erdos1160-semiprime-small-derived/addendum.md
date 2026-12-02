# Small derived groups of arbitrary higher class: joint mixed-cofactor quarter bound

This note is an addendum to the [pinned metabelian-cyclic source](../erdos1160-semiprime-metabelian-cyclic/proof.md) (proof SHA-256 `adf3a0597bf3b35eb4d2a9bde743db573d57a5e5e6e0cbec44eff8aa997a229e`; manifest SHA-256 `5861e7c356a79150dca95092dd23b4ff06bb270755fa7082e44f13a28e9e00b0`). Terms, quotient types, first odd action normalization, and upper/lower group presentation book-keeping are as defined and proved there. The companion checker includes all cases, not just the incremental numerator.

For a≥0 and c in {15,21}, let T_c(a) count non-soluble isotypes of order c·2^a for which N=O₂(G) satisfies at least one of:

1. N has nilpotency class at most three;
2. N is metabelian and γ₃(N) is cyclic;
3. Writing |N|=2^n, the derived group W=N′ has |W|≤2^(n/7).

Then the **single aggregate** satisfies 4 T_15(a)<g(2^(a+4)) and 4 T_21(a)<g(2^(a+5)) for all a. The remaining non-soluble groups are those with N of class ≥4, with nonabelian derived group or noncyclic third term, and with 7 log₂|N′|>log₂|N|. In particular the new tranche does not assume W abelian or equal a lower-central subgroup other than N′ by definition.

## Count for arbitrary W of small order

Only class ≥4 needs a new numerator; it implies at least three nontrivial derived layers beneath N, so w=log₂|W|≥3, and center index at least 16. We may overcount intersection with the higher metabelian tranche; doing so does not affect the proved aggregate inequality. Let d=d(N) and let A=N/W, of order 2^{n−w}. As A/2A=N/Φ(N), the first marked odd action of H on A/2A still normalizes through the same exponent-filtration parabolic of the abelian group A. The number of A isotypes marked with a normalized action remains A_p(n−w,d). The center and cohomology account gives the same |GL(d,2)|·2^{d(n−d)+3n−16} factor for the extension by H, independently of whether W is abelian.

The number of W isotypes of order 2^w is at most

    2^{binom(w,2)+binom(w,3)} = 2^{(w³−w)/6}.

Elementary proof: a finite 2-group has a normal series with successive central factors of order two, by repeatedly taking a central subgroup of order two in the quotient. Write it as descending tails K_i=〈x_i,…,x_w〉, with K_i/K_(i+1) central in W/K_(i+1). Each x_i² has at most 2^{w−i} possible tail words. Each [x_i,x_j], i<j, belongs to K_(j+1) and has at most 2^{w−j} possible tail words. Their total logarithms are binom(w,2) and binom(w,3), respectively. A consistent array determines the isotype: the abstract tail subgroup is finite by recursive application of the shorter tail presentation; conjugation from the next earlier generator sends it inside itself by the relators, hence onto itself by injectivity and finiteness. Induction gives a normal-word count of at most 2^w for the whole presentation, and its surjection onto any matching W of that order is an isomorphism. This is a universal upper, not a tabulation or a claim every array is consistent.

For fixed W and marked A, choose lifts y_1,…,y_d of the cyclic basis of A. Their individual conjugation automorphisms of W can be recorded using at most |Aut(W)|^d≤2^{dw²} choices: an automorphism of W is determined by images of at most w generators, each chosen from 2^w elements. They are allowed to be noncommuting (conjugations by commutators can be inner in W); counting every tuple gives an upper. The remaining commutator and cyclic power words of the lifts all lie in W, at most 2^{w d(d+1)/2} choices. These data present N: the marked W is a normal subgroup by its recorded conjugation relators, and the quotient has the fixed abelian presentation A. The finite universal presentation thus has order at most |W||A| and maps onto any matching N of that order. Neither the existence nor independence of all formal choices is asserted.

The new integer numerator per H is therefore

    U_small(n,p) = sum_{w≥3,7w≤n; 2≤d≤n−w}
      A_p(n−w,d)|GL(d,2)| ·
      2^{(w³−w)/6 + dw² + w d(d+1)/2 + d(n−d)+3n−16}.

The number of finite group isotypes in the new portion is no more than this count even without subtracting its overlap with the earlier packet.

## Analytic and finite aggregate

The checker adds U_small for both H values to the previous exact integer sum, checking the strict factor four against the independent dyadic receiver for all n=0,…,75 at each cofactor. The same minimum bit-length gaps 3 and 14 hold. There is no change to the previous exact prefix or normalization of already included classes.

Also the new contribution fits in the **same** analytic envelope used for each previous kernel tranche and fixed H. Indeed, using |GL(d,2)|≤2^{d²}, A_p≤(n+1)² 2^{3(n−w−d)}, and d≤n−w, the cubic terms satisfy

    .5 wd²+dw²+w³/6
      ≤ .5 w(n−w)²+(n−w)w²+w³/6
      = .5n²w−w³/3
      ≤ (1/14−1/1029)n³.

For the last inequality the preceding function increases on 0≤w≤n/7 (derivative .5n²−w²≥0). The remaining quadratic terms satisfy dn+.5 dw ≤(n−w)(n+.5w)≤n², and linear/profile exponent charge is at most 6n. No dimension has been treated as an independent marked isotype parameter except the counted (w,d), contributing at most (n+1)² terms. Hence

    U_small(n,p) ≤ (n+1)^4 · 2^{(1/14−1/1029)n³+n²+6n}.

For n≥75, the cubic advantage absorbs even the increased quadratic: 75(2/27−1/14+1/1029)>5/27. Thus this bound is no larger than the old common envelope (n+1)^8·2^{2n³/27+22n²/27+(995/144)n+4}. The same increasing envelope handles the other quotient at n−1. There are now at most eight contributions (two quotients and four kernel tranches); the already charged factor eight suffices without enlarging the old loss. In detail, the previous analytic gap lower bound (2/27)n²−(3871/720)n−11>2 for n≥75 remains unchanged. Together the explicit finite and infinite intervals prove the joint strict quarter.

This is a written proof plus exact replay for a bounded majorant (run `node control.js | diff -u REPLAY.log -`), not Lean or a general classification at higher class. For the four simple/almost simple quotients and independent dyadic receiver see the pinned proof. No additional classification source is needed for the elementary W chart.

## Separate nonmetabelian caution

In class four, W′ is central in N since W′≤γ₄(N), but one cannot replace W′ by γ₄(N) or use the metabelian full-rank Jacobi bound. The exact two-sided swap gives α_t(b_ij)=A⁻¹ b_ij B for fixed products A,B of already-recorded spokes; projecting into W/W′ legitimately yields the projected rank condition. Relative enumeration of the missing W′ lifts and actions is an open additional charge outside the small-derived tranche above.
