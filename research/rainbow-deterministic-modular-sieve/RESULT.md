# Deterministic below-3 exponential bounds for modular rainbow 2-factor counts

Given a simple edge-colored graph on n vertices with n named colors, count its spanning undirected 2-factors that use every color exactly once. This includes any root deletion from any one-factorization of K_(n+1), with arbitrary surviving edge restrictions. There is no promise on the root, coloring symmetry, restriction density, or count. We prove deterministic polynomial-space bounds (polynomial time factors suppressed):

| Desired count | Working field | Worst-case time |
|---|---|---|
| modulo 2 | F4 | O*(2.823^n) |
| modulo 3 | F3 | O*(2.760^n) |
| modulo 7 | F7 | O*(2.902^n) |

These beat the directly proved O*(3^n) modular ternary coefficient sieve for this problem, not a verified fastest published benchmark, a decision oracle, or a listing algorithm. A modular zero does not mean the original count is zero. We do not claim exact integer counting in this packet, a decision result, literature priority or Lean verification.

## Coefficient and exact three-point functional

For each color c put F_c(x) = sum_{uv in E_c} x_u x_v. The coefficient of x_1²⋯x_n² in the product counts each allowed undirected factor exactly once because the colors partition allowed unordered edges. In particular it does not count orientations or divide by their multiplicities.

Given a field K with three distinct grid nodes s_i, define L(f) = sum_i f(s_i)/prod_{j≠i}(s_i−s_j). On degree at most two Lagrange interpolation gives the quadratic coefficient. Thus L annihilates exponents 0 and 1 and is 1 at exponent 2. On any polynomial of total degree at most 2d in d variables, applying L in every coordinate extracts the coefficient of their squared product: every surviving monomial has every exponent at least two, so the total cap forces exactly two. The unrestricted pointwise baseline streams 3^n evaluations. In a homogeneous unshifted problem one can also fix one variable to 1 when using the cubic roots of unity, a constant factor. Do not make that normalization after the inhomogeneous shifts, as it can admit lower-degree terms.

## Shift, exact prune, and polynomial-space low evaluator

Choose arbitrary constants a_c and form P_a=prod_c(F_c−a_c). Its degree-2n part is the original product; lower-degree terms cannot affect the target. Partition variables into b low and h=n−b high. At a high grid point η put C_c=F_c(0_low,η). If more than 2b of C_c match a_c, more than 2b low factors have zero constant, so the sought low coefficient is zero. This prune is exact for every shift, irrespective of performance.

At any remaining high point, stream all 3^b low grid points ξ. Substitute tξ_j for each low variable and multiply the resulting univariate factors C+Lt+Qt² modulo t^(2b+1). The coefficient of t^(2b) is the degree-2b homogeneous part of the low polynomial, evaluated at ξ. Sum with the product Lagrange weights to extract exactly the squared low product. Stream the high tensor sum to extract the squared high product; after the low coefficient, the high total degree is at most 2h. This evaluates a live point in O*(3^b) time and polynomial space, without an exponential degree-vector table; the replay uses a separate capped multivariate table only as a finite test oracle.

Over F4 the true coefficient is in the embedded F2 because the original edge coefficients are 0 or 1. Evaluations can use all of F4 without affecting the final exact modulo-2 interpretation. Lookup operations are on fixed size field tables. The tests use both grids containing zero and grids of cubic roots.

## Deterministic worst-case shift selection

Uniform independent shifts a_c in K make the number of matching constants at every fixed high point Bin(n,1/q), with q=|K|. No independence across different grid points is needed. The mean number of live high points is exactly 3^h Pr[Bin(n,1/q)≤2b].

Fix one shift at a time to minimize the exact conditional expectation of that number. Precompute the integer tail numerator B(m,k)=sum_{j≤k} binom(m,j)(q−1)^(m−j), set to 0 for k<0 and q^m when k≥m. After j fixed shifts, stream all high points to evaluate all q candidates for the next shift. If a point already has z matches and the candidate matches the next constant, it contributes B(n−j−1,2b−z−1); otherwise it contributes B(n−j−1,2b−z). Every next score has denominator q^(n−j−1); choose a minimum numerator. The average over candidates is the previous conditional score, so the final live count cannot exceed its original expectation. The score integers have O(n) bits since q is fixed. Selection and all dead-point work cost only polynomial times 3^h, with no persistent grid table.

For p=1/q and b=floor(βn), 2β<p, the lower Chernoff tail is Pr[Bin(n,p)≤2b]≤exp(−nD(2β||p)), where D(t||p)=t log(t/p)+(1−t) log((1−t)/(1−p)). This follows from exponential Markov with negative tilt, optimized at t. Multiplying the count of live points by the per-point work bounds the live phase by polynomial times 3^n exp(−nD(2β||p)). The total base is at most max(3^(1−β),3 exp(−D(2β||p))); flooring b costs at most a constant. The replay uses β=j/2000, j=152,111,61 for q=3,4,7. It verifies the claimed bounds L/1000, L=2760,2823,2902, entirely with integer inequalities. For d=2000 and a=2j, the checks are 3^(d−j)1000^d<L^d and 3^d d^d(q−1)^(d−a)1000^d < L^d q^d a^a(d−a)^(d−a).

The algorithm does not need the matching-in-each-color property except for efficient straightforward evaluation; it applies to the squared-product coefficient of any product of n explicit homogeneous quadratics in n variables over the indicated fields.

## Exact controls and literature

Run python3 replay.py. The test checks all ordered triples of distinct field nodes, 507 independently computed binomial tails, and exact conditional scores against all small shift completions. It checks all 1,032 allowed-edge restrictions of circular K4 and K6 after root deletion in all three fields, compares exact univariate and multivariate low coefficients including pruned points, and uses two separate exact integer graph-counting reference implementations. Additional tests vary root, factorization and split on full K6,K8,K10. Every modulus has a demonstrated instance with positive count and zero residue.

The closest verified methodological predecessor is [Björklund–Husfeldt–Lyckberg, Computing the permanent modulo a prime power](https://doi.org/10.1016/j.ipl.2017.04.015), which gives exponential improvements for ordinary permanent residues via Ryser, randomized tabulation and finite-field vanishing. Ordinary permanent, hafnian and Hamilton-cycle counting algorithms, including [the 2026 ICALP paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.138), address different count functionals; we found no checked reduction preserving their bases for the global-color undirected count after deletion. [Pratt](https://arxiv.org/abs/1807.06194) and [Brand–Pratt](https://arxiv.org/abs/2005.05143) cover general apolarity and differential extraction. [Rainbow cycle cover optimization](https://doi.org/10.1002/net.21869) minimizes a cycle-cover objective under a different color constraint, not these residues. Literature searches on globally rainbow undirected 2-factor counts modulo 2, 3 and 7 did not identify a published same-model competing bound; this does not establish priority.
