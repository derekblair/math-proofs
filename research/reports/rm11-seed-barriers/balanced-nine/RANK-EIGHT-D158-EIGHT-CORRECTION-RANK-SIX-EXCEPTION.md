# A budget-eight deficient short side has one remaining phase geometry

In the distance-158, weight-136, rank-eight reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the [budget-eight rank bound](RANK-EIGHT-D158-EIGHT-CORRECTION-RANK-AT-LEAST-SIX.md) leaves only rank six for a deficient short affine hull. The rank-six case below forces all eight short corrections to be ordinary, with no collapsed pairs or opposite corrections. This is a written argument with finite exact checks, not Lean verification or an exclusion of every rank-six case.

Keep the preceding notation. The rank-six short frequency hull U is the zero set of a nonzero linear form, and write b=1_U for its affine indicator. A vanishes off U. The correction count is eight, with e(y) the eight affine signed character bits and j(y) their weight. Since T=8−2j and T≡2 modulo four off U, j is odd there. Its affine parity on the whole space is either constant one or 1+b. Set q₀(e)=binom(wt(e),2) modulo two. The four off-hull scalar values give Q=q₀(e) there. In either parity case Q differs from q₀(e) by bℓ for an affine form ℓ.

## Constant odd parity

Write Q₀=q₀(e). If bℓ is non-affine it is the indicator of an affine codimension-two flat. Translate that flat to a linear flat. Translation multiplies a correction sign and its Walsh coefficient by the same character, preserving their product. The existing [6,888-case affine codimension-two check](w136-d158-budget8-rank5-pins-0403.py) used only the odd-cube projection, rank and relative signs, so it applies to this flat as well and produces a forbidden negative relative pin. If bℓ is zero the old constant-odd obstruction applies directly.

The remaining term is b itself. The polar rank of Q₀ is then six. Projection of e onto the odd eight-cube modulo the all-one line has full image, with a one-dimensional kernel spanned by v. If b is constant along that kernel, its nonzero linear part factors to a nonzero character of the six-dimensional quotient. The [affine twist replay](w136-d158-budget8-rank6-affine-twist-0423.py) shows that for every such character the eight relative Walsh coefficients of q₀(e)+eᵢ have mixed signs: 21 characters have two negatives, 35 have four, and seven have six. Thus neither constant term can give all nonnegative relative pins.

So b varies along v. Each q₀(e)+eᵢ is invariant under the kernel, whether the original bits translate by zero or by the all-one vector. Adding b cancels each relative Walsh sum in pairs. Consequently all eight correction locations are outside the quadratic phase Walsh support.

## Mixed parity

On b=0 the image of e is a coset of a d-dimensional direction P in the even eight-cube, translated to odd parity. On b=1 the direction is the same and the offset differs by an odd vector t. On the b=0 slice let B be the dot-product form restricted to P. Both slice quadratics have the same polar part, so when ℓ is constant on the kernel of the map to P, the exponent on b=1 differs from that on b=0 by a linear functional c on P and a constant s. The full polar rank is rank(B)+2 when c is outside the row space of B, and rank(B) otherwise.

Let Wᵢ be the unnormalized Walsh transform on P of the off-hull sign (−1)^(q₀(e)+eᵢ). Up to the common positive fiber multiplicity, the two slices contribute Wᵢ(0)+(−1)^(tᵢ+s)Wᵢ(c) to each relative pin. Test the two possible signs per i; simultaneous choice needs an odd number of minus choices, since t is odd and adding s flips eight bits. If ℓ is not constant on the kernel, the on-hull sum cancels; the full rank condition is rank(B)=4 and only the sign of Wᵢ(0) matters. These rank conditions force d≥4, and d≤6 because each slice has dimension six.

The [exact mixed-parity replay](w136-d158-budget8-rank6-mixed-parity-0423.py) enumerates the binary row-echelon direction spaces, every odd affine offset, and every rank-compatible cross functional. It checks 52,416 kernel-varying cases and 164,768 factoring cases. None permits all eight nonnegative relative pins. Thus mixed parity cannot occur.

## The surviving exception

A deficient short side has constant odd parity, Q=Q₀+b with b varying on the kernel, and all eight corrections outside the short phase support. Collapsed corrections require the phase support, so none occurs, and the budget leaves no opposite corrections. Off U the two signed scalar palettes give opposite residues modulo eight. On U the extra phase bit b reverses the correction-only residue, forcing A≡4 modulo eight. Since the short hull has codimension one, its unnormalized centered transform is twice a six-variable transform. The weight of the six-variable row is therefore 2 modulo four. The full seven-variable centered row repeats that row twice, so its weight u is 4 modulo eight.

The short centered row is invariant under translation by the spatial normal to U, and this translation exchanges the two phase halves because b varies on v. The two halves each have u/2 occupied short centered sites. The eight ordinary corrections all consume capacity on the same opposite phase half. The usual opposite-mean capacity has upper side 64−u/2−8, so at ambient size 35 and short size s, it requires
`64-u/2-8 >= 16-2*floor((87-s-u)/3)`.
In particular 7u≤588−4s. This significantly narrows the remaining rank-six input without asserting that every such input is inconsistent.
