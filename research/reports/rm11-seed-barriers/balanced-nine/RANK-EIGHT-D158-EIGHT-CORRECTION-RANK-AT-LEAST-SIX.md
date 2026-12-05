# At budget eight, a short side must have affine rank at least six

This is a necessary condition in the budget-eight, distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The argument combines a written reduction and a small exact census. It is not Lean verification and does not settle the original conjecture.

Keep the notation of the [budget-six rank theorem](RANK-EIGHT-D158-SIX-CORRECTION-RANK-OBSTRUCTION.md): U is the short-side frequency hull, A vanishes off U, T is the Walsh row of k signed local corrections, and σ=(−1)^Q is the rank-six quadratic sign. If U is proper and k≤8, the budget-six theorem excludes k≤6. Off U the even residue T≡2 modulo four excludes odd k. Hence k=8.

Let j count negative terms among the eight correction characters times their signs. Then T=8−2j, so j is odd off U. If dim U≤5, the affine parity of j must be odd everywhere, since a nonzero affine function cannot be supported on U of size at most 32. The vector e of eight affine sign bits therefore lies in the odd eight-cube. Put Q₀=binom(j,2) modulo two. Off U the scalar palette gives Q=Q₀: for j=1,3,5,7 it gives positive, negative, positive, negative respectively.

The polar form of Q₀ is pulled back from the dot product on the even direction space of the eight-cube. Its radical is the all-one line, and the quotient has dimension six. On the odd cube, q₀(e)+eᵢ, where q₀=binom(wt(e),2), is invariant under complementing all eight bits, because both summands flip. Its sign average over the odd cube is −1/8, by summing the four odd weight levels. If Q=Q₀, rank six forces the affine image to project onto the whole quotient. Every relative pin coefficient fᵢ W_Q(xᵢ) would then be −16. This contradicts the required nonnegative coefficient.

So Q xor Q₀ is a nonzero quadratic supported in U, and its support has size at least 32. This excludes ranks at most four. In rank five Q xor Q₀=1_U. Its polar rank is two, so the polar rank of Q₀ is at least four.

## Exact rank-five check

Use coordinates on the odd cube modulo complement by choosing the representative with eighth bit zero. In the quotient, enumerate the direction P of the projected affine image of e. For dimensions d=4,5,6 there are respectively 651, 63 and 1 possible spaces, and all their affine cosets are used. Compute each of the eight Walsh rows of the sign (−1)^(q₀(e)+eᵢ) explicitly on each affine image.

The annihilator of U has dimension two. Its intersection with the pulled-back dual of P has dimension c=0,1,2. For c=0 its two forms can be taken as independent kernel coordinates. For c=1 take one nonzero form on P and one kernel coordinate. For c=2 both forms are on P, so only their two-dimensional span matters. These normalized forms are exhaustive by choosing a basis of the annihilator and a complement for the affine map's kernel. Add the polar form of the indicator 1_U and keep only rank six.

From Q=Q₀ xor 1_U, the relative pin coefficient equals 2^(6−d) times W(0) minus the phased sum of W on the nonzero forms in the intersection, with the same factor on that sum. Here W is the Walsh row on P. For a fixed representative of the affine image, its projected intersection with U may have a translated offset, so each term has the sign given by a common character of the intersection. For dimension one both signs must be checked; for dimension two the three signs are a,b,ab. This follows by summing over the kernel, then subtracting twice the sum on U. The possible relative coefficients are −16, 0 and 16, as required by the rank.

The [exact replay](w136-d158-budget8-rank5-pins-0403.py) checks all 3,864 surviving polar-rank-six arrangements and all 6,888 cases after the compatible affine character signs are included. Every case has at least one coefficient −16. Thus rank five is also impossible, leaving only ranks six and seven.
