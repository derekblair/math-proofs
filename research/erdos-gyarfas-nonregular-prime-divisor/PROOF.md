# Nonregular covers: a single prime divisor at least 11 suffices locally

Consider a rank-two theta or barbell template from the [four-cell ladder](../erdos-gyarfas-all-class-two-ladder-covers/PROOF.md) or the [six small cubic bases](../erdos-gyarfas-six-cubic-class-two-covers/PROOF.md). In a connected cover with faithful class-two monodromy G, normalize the template with two gains u,v. If the finite order m of c=[v,u] has a prime divisor p≥11, the cover contains a simple cycle over this template of length at most 64 (at most 32 for the K4 template). Other prime factors of m and additional relations on u,v are unrestricted. The same conclusion holds for c of infinite order by the infinite conjugacy argument in [the general transfer](../erdos-gyarfas-nonregular-class-two-covers/PROOF.md), applied only to the collision elements of this word: a nonzero horizontal difference has a nontrivial infinite-order commutator with at least one of u,v.

These are conditions on a selected pair, not the claim that every nonabelian monodromy contains such a pair on one of the eligible local templates.

## Work before imposing any extra generator-power relations

Use the universal group U of integer triples with lower-tensor product (x,y,z)(x',y',z')=(x+x',y+y',z+z'+yx'). Map its generators to u,v. Put r=2z−xy, so r adds with cross term yx'−xy'. Any element with zero horizontal coordinates maps to a power of c and is central in G. Each generic literal cycle word from the previous packets has total gain 1 already in U. At every repeated base vertex, two prefixes differ nontrivially in U. The horizontal difference has both coordinates bounded in absolute value by 5; if both vanish, the nonzero central difference has absolute tensor coordinate at most 5. The latter cannot vanish in G and cannot fix any sheet, since a nonidentity central permutation in a faithful transitive group fixes none.

## Only one horizontal line can matter

Fix an initial sheet x0. For any two elements of U whose images fix x0, the commutator also fixes x0 and is a power of c determined by the determinant of their horizontal coordinates. Thus m divides that determinant, and their horizontal reductions modulo p are pairwise symplectically orthogonal. The reduction of this preimage subgroup is a subspace contained in a line L of F_p² (if zero, pick any line). Conjugation by any element of U preserves all horizontal coordinates, so L also contains the horizontal reductions of all elements fixing x0t^j for t in U.

Choose t whose horizontal reduction is complementary to L (possible because the two universal generators span F_p²). For a nonzero same-base difference δ, if its horizontal reduction is outside L, it never collides. Otherwise its nonzero horizontal reduction lies in L: nonzero follows from the coordinate cap and p≥11. There is at most one residue of j modulo p for which δ can fix x0t^j. Indeed, two such hits would give two members of the x0 stabilizer whose quotient is a central power of c, with exponent the difference of the shifts times the nonzero determinant modulo p. The quotient is the identity, so the two shifts coincide modulo p. This is a necessary congruence, not a claim that each shift in the residue class gives the same action.

## Group together collisions that forbid the same shift

Write the horizontal displacement of δ as kℓ with ℓ its signed-normalized primitive integer direction. The integer k is nonzero with |k|≤5, so invertible modulo p. If δ and δ' have the same primitive direction and the same ratio r/k modulo p, they forbid at most one residue between them. To see this without assuming anything about extra relations, suppose t^j δ t^(-j) and t^j' δ' t^(-j') both fix x0. Raise the two conjugates to k' and k respectively, where k and k' are their multipliers in direction ℓ. Their horizontal coordinates agree as integers, so the quotient is central and in the stabilizer, hence trivial. Modulo p its doubled central exponent equals 2kk' times det(t,ℓ) times j−j', up to sign: the original ratios cancel, and powers scale log-central coordinates exactly. The factors are units, so j=j' modulo p. This argument applies even when m is composite; the vanishing central quotient implies divisibility by m, hence by p.

The replay counts distinct keys (primitive direction, r/k) in each slope bucket for p=11 through 47. All maxima are at most 9. For p>50 no distinct rational slopes merge: the determinant of two primitive coordinate pairs is an integer of absolute value at most 50. The rational count (using exact reduced fractions instead of residues) is also at most 9. A modular reduction of equal rationals with denominators dividing k cannot split a key. Thus fewer than p residues of j are forbidden, and one of j=0,...,p−1 yields a simple lift of the given word.

Run the following command from this directory and compare with REPLAY.log:

    node replay.js ../erdos-gyarfas-all-class-two-ladder-covers/rank-two-witnesses.json ../erdos-gyarfas-six-cubic-class-two-covers/shape-witnesses.json

The replay uses doubled log-central coordinates and verifies both closure and the pair roster from the base words. This transfer is a paper proof with exact replay, not a Lean verification. It does not address all pairs whose commutator orders are supported on the primes 2, 3, 5 and 7.
