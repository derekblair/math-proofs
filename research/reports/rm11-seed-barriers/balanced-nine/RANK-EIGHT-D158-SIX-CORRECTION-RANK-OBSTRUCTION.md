# With six corrections, a deficient short side must have rank five or six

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

Hence any deficient side at distance 158 and correction budget at most six has rank five or six, uses exactly six local corrections, and contains the tangent radical. In rank five it also satisfies the indicator identity above. This removes rank four and lower at this budget without a chart census; it does not eliminate the remaining rank-five or rank-six short sides.

## Frequency residue in rank five

In codimension at least two, A is divisible by four and j is even at every frequency. The two signed palettes for A−3T have residues six and two modulo eight. Consequently the exponent Q differs from Q₀ exactly by A/4 modulo two. For rank five, the indicator identity forces A≡4 modulo eight at every frequency in U. Equivalently, the centered ternary row has support size 4 modulo 8: a five-dimensional Walsh transform is multiplied by four when lifted to the seven-dimensional tangent row, and all its coefficients have the same parity as the five-dimensional support size.

## Application to a twelve-point short side

At size twelve and rank five, the affine-basis enumeration has 14,734,720 normalized signed charts. Using the rank-five residue above and correction budget six leaves 403,785 scalar charts, all requiring six local corrections. They give 53 short Fourier histograms. The exact joint energy, cross term and signed-mass check over 212 scopes rejects all of them. The 37-point distance-158 case with minimum cut twelve therefore has no rank-five short side. Ranks six and seven are not covered by this calculation.

Decode and extract [the source-only replay](w136-d158-min12-r5-w6-complete-0346.tar.gz.b64) and run `bash replay.sh` with Bash, Python 3 and C++20.
