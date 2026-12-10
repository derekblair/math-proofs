# The unit-containing eight-period maximum is 1,344

**Result.** In the prescribed Q9 eight-leaf-star class, the exact maximum with an order-eight leaf-translation group containing a coordinate unit is **1,344 positive edges**. The explicit witness has exactly eight periods. This strengthens the parent rank-three dossier's upper bound 1,360 for the unit-containing type only. It does not change the overall rank-three maximum 1,368 or the broader 1,369–1,371 interval.

## Analytic upper bound

Move the unit period to the last leaf coordinate. Its period condition makes the lower sign in that direction equal to a constant times (-1) to the seven-coordinate parity. The positive central positions (“holes”) are invariant under this unit. Every lower edge with two holes must be negative, so the projected set of holes in Q7 lies entirely in one parity shore. This is stronger than independence. The signed internal contribution of the unit-direction edges cancels their contribution to the negative hole–hole edge term, so the Q9 excess above 1,024 is twice the seven-cube objective. The other two period generators project to a rank-two even subgroup; there are four sheets.

After gauging, the quotient is a simple 7-regular bipartite signed graph on 32 vertices. Each shore has 16 vertices. Simplicity follows since a projected nonzero period has weight four, not one or two. Fully frustrated squares cancel the two opposite paths of length two, so the signed quotient adjacency squares to 7I. For its rectangular shore matrix M this gives M Mᵀ = 7I. This cancellation applies to any compatible switching phases.

Place the holes on the left and write u for its ternary spin vector with w zeros. The right shore has no holes. The quotient objective is at most sum |f_j| + w, where f=Mᵀu and sum f_j²=7(16−w). The exact objective is even: the occupied edge count is 7(16−w), and its sum of signed products has the same parity as this count, so adding w makes it even.

- When w≥1, Cauchy gives sum |f_j| + w ≤ sqrt(112(16−w))+w <42. The strict bound is equivalent to w²+28w−28>0 for 1≤w≤16. By parity the quotient score is at most 40.
- When w=0 each |f_j| is a positive odd integer. For every positive odd a, 4a≤a²+3. Summing gives sum |f_j| ≤ (112+48)/4=40.

Thus the total positive count is at most 1,024 + 2·4·40 = 1,344.

## Attainment and replay

The executable check constructs the Q7 quotient with generators 15 and 51, finds a binary spin pair of score 40, and uses no holes in its lift. The last leaf coordinate is independent in the switching function. It independently checks all 4,608 square conditions and tests all 256 leaf translations. The full group is [0, 15, 51, 60, 128, 143, 179, 188], with coordinate unit 128.

Run `python3 verify_unit_rank3.py`. The upper argument is written, the witness is checked exactly with ordinary Python, and no broader conjecture claim is made. `UnitRankThreeArithmetic.lean` checks the two scalar inequalities in standalone Lean 4.27.0 with matching Mathlib (standard axioms only), not the orbit reduction or entire graph theorem.
