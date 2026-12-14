# Independent moment bound for the all-even rank-three types

This is a second upper check for the two bipartite signed quotients in the parent dossier. It does not redo the odd-period bound or prove the unresolved prescribed-star interval.

Let M be the signed 16-by-16 matrix across the two shores. It has eight entries of magnitude one per row and column and satisfies M Mᵀ = 8 I. The quotient score with independent holes is the signed occupied-spin edge sum plus the number w of holes. The spectral bound is sqrt(2)(32−w)+w, hence a score ≥43 would have w≤5. Put the shore with fewer holes on the left, testing both M and Mᵀ.

Let l,r be the left and right hole counts, let s be the common neighbor count when l=2 (zero otherwise), and put f=Mᵀu for the left ternary spin vector u. There are 8l−2s odd fields, the squared norm of f is 8(16−l), and right holes are permitted only outside the union of the left-hole neighborhoods. At an optimum every right hole has f=0: its field is even because it has no left-hole neighbor, and if nonzero then filling the hole raises the score. Every other right vertex contributes at most its absolute field.

An exact integer moment DP on the allowed magnitudes leaves only l=1,r=2 as capable of score 43. It forces eight odd fields of magnitude 3, two zero fields among the even columns, and the other six even magnitudes 2,2,2,2,4,4. The checker then uses the inverse condition M f=8u. It tests the correct zero at the alleged left hole and uses congruences mod 4 and 8 to enumerate only the remaining sign candidates. None meets all the other exact row equations. The two all-even upper bounds are therefore 42 in the quotient, consistent with the attained 1,360 positive edges in Q9.

Run `python3 verify_even_upper.py`. It reconstructs the two signed matrices and checks their orthogonality, then tests both matrix orientations. Expected surviving sign candidates before the final row test: 10,752 per orientation for basis (15,51,85), and 132,096 per orientation for basis (15,51,195). This is an independent exact numerical check, not a Lean proof.
