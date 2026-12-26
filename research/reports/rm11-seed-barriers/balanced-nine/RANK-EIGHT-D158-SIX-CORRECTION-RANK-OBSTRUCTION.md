# Every short side has full affine rank at budget six

This is a written rank restriction for the distance-158, weight-136, rank-eight reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It strengthens the [budget-four rank obstruction](RANK-EIGHT-D158-FOUR-CORRECTION-RANK-OBSTRUCTION-AND-TWELVE-CUT.md) in a different budget range. It is not Lean-verified or a solution of the original conjecture.

Use the same notation as in the preceding proof: the normalized short-side affine hull is a linear subspace U of the seven-dimensional frequency space, the centered Walsh row A vanishes off U, and T is the Walsh row of the k signed local corrections. The scalar relation is T+A≡2 modulo four, with A−3T equal to σ times one of 6, −2, −10, −18; σ is a quadratic sign of polar rank six.

Suppose that U is proper and k≤6. The budget-four obstruction rules out k≤4. Off U the residue forces T even, so k is even, and consequently k=6.

On any affine hyperplane disjoint from U, T takes only the values ±2 and ±6. On these four values the scalar relation gives the exact identity

`σ = (T³−28T)/48.`

On that hyperplane T is a sum of six signed characters. Any product of three of these characters is either one character from the list (if an index repeats) or a product of three different ones. The displayed formula therefore has Walsh support of size at most 6+binom(6,3)=26. The restriction of the rank-six quadratic sign cannot have rank six, since that would give 64 nonzero Walsh coefficients. In fact such a hyperplane has rank four: restriction loses at most two from the polar rank.

The direction of each of these hyperplanes contains the radical of the original polar form. Otherwise, it would project bijectively to the six-dimensional symplectic quotient by the radical and its restriction would still have rank six. Intersecting the directions of all hyperplanes disjoint from U gives U itself. Thus the radical line lies in U.

Now suppose U has codimension at least two. Write T(y)=6−2j(y), where j counts the negative terms among its six signed characters. Modulo two, j is an affine form. It vanishes off U, since T≡2 modulo four there. A nonzero affine function on seven variables has support at least 64, while U has size at most 32. Thus j is even everywhere. In particular A is divisible by four at every frequency.

Let Q₀=binom(j,2) modulo two, the sum of all pairwise products of the six affine sign bits. On even j in {0,2,4,6}, the scalar identity above gives σ=(−1)^Q₀ off U. The polar form of Q₀ is pulled back from the dot product on the even subspace of six binary coordinates: on that subspace the all-ones vector is its radical and the rank is four. Thus Q₀ has polar rank at most four.

Let Q be the exponent of σ. The Boolean quadratic Q xor Q₀ is zero off U and is not identically zero, because Q has polar rank six and Q₀ has rank at most four. A nonzero Boolean quadratic in seven variables has support size at least 32. Therefore U has rank at least five. If it has rank five, Q xor Q₀ is exactly the indicator of U. Its polar form has rank two, so Q₀ must have rank four. More precisely, their polar images meet trivially, as both ranks must add to six.

This first step leaves rank five or six for a deficient side at distance 158 and correction budget at most six, uses exactly six local corrections, and contains the tangent radical. In rank five it also satisfies the indicator identity above. This removes rank four and lower at this budget without a chart census; it does not eliminate the remaining rank-five or rank-six short sides.

## Frequency residue in rank five

In codimension at least two, A is divisible by four and j is even at every frequency. The two signed palettes for A−3T have residues six and two modulo eight. Consequently the exponent Q differs from Q₀ exactly by A/4 modulo two. For rank five, the indicator identity forces A≡4 modulo eight at every frequency in U. Equivalently, the centered ternary row has support size 4 modulo 8: a five-dimensional Walsh transform is multiplied by four when lifted to the seven-dimensional tangent row, and all its coefficients have the same parity as the five-dimensional support size.

## Application to a twelve-point short side

At size twelve and rank five, the affine-basis enumeration has 14,734,720 normalized signed charts. Using the rank-five residue above and correction budget six leaves 403,785 scalar charts, all requiring six local corrections. They give 53 short Fourier histograms. The exact joint energy, cross term and signed-mass check over 212 scopes rejects all of them. The 37-point distance-158 case with minimum cut twelve therefore has no rank-five short side. Ranks six and seven are not covered by this calculation.

Decode and extract [the source-only replay](w136-d158-min12-r5-w6-complete-0346.tar.gz.b64) and run `bash replay.sh` with Bash, Python 3 and C++20.

## Signed pins exclude rank five altogether

The signed pin condition removes the entire rank-five option, independently of the short-side size. It also eliminates one of the two residue patterns at rank six.

Suppose j is even everywhere. Let e(y)∈E be the vector of six affine sign bits, where E is the even subspace of the six-cube. Then Q₀(y)=binom(j(y),2) modulo two is the pullback of the quadratic q₀(e)=binom(wt(e),2) on E. Its polar rank is at most four, and the radical of the form on E is the line spanned by 111111.

Write R=Q xor Q₀. If dim U=5, the preceding argument gives R=1_U. If dim U=6, take a coordinate t with U={t=0}. A quadratic R vanishing on t=1 must be (1+t)ℓ, where ℓ is affine in the other coordinates: writing R=p+tℓ and taking t=1 gives p=ℓ. Because the polar rank of Q is six, ℓ cannot be constant. Thus in both cases R is the indicator of an affine codimension-two flat K. Its polar image is the annihilator of the direction of K, and has rank two.

The rank of Q is six, so the ranks of Q₀ and R are four and two and their polar images are disjoint. On the full frequency space, the affine map e projects surjectively to E/<111111>, since the polar form of Q₀ has rank four. This projection is still surjective on K. Indeed the annihilator of the linear projection's kernel is the polar image of Q₀, while the annihilator of the direction of K is the polar image of R. Their intersection is zero, so the direction of K plus the kernel is the whole space.

For each correction location xᵢ, with sign fᵢ, the coordinate character is (−1)^eᵢ(y)=fᵢ(−1)^{xᵢ·y}. The function (−1)^{q₀(e)+eᵢ} is constant on cosets of 111111: both q₀ and eᵢ flip there. Its average on E is −1/4 for every i; the signed sums at weights 0, 2, 4 and 6 are 1, −5, −5 and 1. Since the projection is uniform both on the full space and on K, the same average applies in both places. At a correction location this gives

`fᵢ W_Q(xᵢ) = 128(−1/4) − 2·32(−1/4) = −16,`

where W_Q is the unnormalized Walsh transform of the quadratic sign (−1)^Q. This violates the signed pin condition: at a correction location, a nonzero phase coefficient must have the correction sign, not the opposite sign. Thus a deficient short side cannot have j even everywhere.

In rank five, j was forced to be even everywhere, so that rank is impossible at budget at most six. In rank six the affine parity bit j vanishes off U, so the only remaining possibility is j mod 2=1_U. Therefore T≡0 and A≡2 modulo four everywhere on U. In a rank-six hull the Walsh row is twice its six-dimensional transform, so the centered ternary support size is 2 modulo 4.

At this point, a hypothetical deficient side must have rank six, use all six local corrections, contain the tangent radical, and have centered support size 2 modulo 4. The earlier finite rank-five exclusion is independent corroboration and is now subsumed by the signed argument.

## The remaining rank-six residue violates a pin as well

It remains to consider rank six, with the parity of j equal to b=1_U. Append b as a seventh affine bit to the six sign bits, obtaining an affine vector e in the seven-bit even space E₇. Let q₀(e)=binom(wt(e),2) modulo two on E₇ and again write Q₀ for its pullback. Off U, b=0 and Q=Q₀, so R=Q xor Q₀ is b times an affine function ℓ. The even space E₇ has dimension six and its dot product is nondegenerate; this dot product is the polar form of q₀.

Let C be the direction of the affine image of e. Write frequency coordinates as independent coordinates for C and for the kernel of the linear part of e. There are two possibilities.

**If ℓ varies along the kernel**, choose one of the independent kernel coordinates h to be ℓ itself. Then Q=Q₀+bh. Its polar rank equals two plus the polar rank of Q₀ restricted to the direction b=0 in C: the b and h coordinates form a hyperbolic pair, and h pairs with no direction in b=0. Thus the restricted rank is four. On b=0 the first six coordinates form the even six-cube E, and the affine image projects uniformly onto E/<111111>, by that rank condition. The signed correction correlation averaged on b=0 is −1/4, as above. Averaged on b=1 it is zero by cancellation in h. Therefore every relative coefficient fᵢ W_Q(xᵢ) is again −16, which is incompatible with the signed pins.

**If ℓ is constant on the kernel**, Q is a function on the affine image of e. Its polar rank six forces C=E₇, so all seven-bit even values are obtained uniformly. Put w=(111111,0). The polar form of q₀ pairs w with e by the bit b(e), and b(w)=0. If the linear part of ℓ is one on w, the polar form of bℓ cancels that pairing, making w a radical vector of Q on E₇. That contradicts rank six. Hence ℓ has linear value zero on w. On b=1, adding w complements the six odd-parity bits, preserving q₀ and bℓ but reversing each of the first six coordinate characters. The signed correlation there cancels in pairs. On b=0, its average is −1/4 as before. This again gives the forbidden relative coefficient −16.

Both possibilities contradict a signed pin. **Thus every short side has full affine rank seven at correction budget at most six.** The calculation does not depend on its number of sites. In particular, in the 37-point distance-158 case all remaining minimum-cut sizes may be treated using only the full-rank short-side census.
