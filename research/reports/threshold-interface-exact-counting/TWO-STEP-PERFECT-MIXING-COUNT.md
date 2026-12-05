# Unrestricted threshold counting through a perfectly mixing positive matrix

## Statement and scope

For any explicitly specified layered depth-d Boolean threshold circuit C on n≥1 free variables, using integer weights and weak comparisons, and any integer D≥1, construct **one fixed strictly positive doubly stochastic rational matrix P of polynomial dimension**, with

* P²=J/N (exact uniform mixing after two ordinary linear steps);
* every entry within relative 1/D of 1/N;
* every nonlinear step is the same coordinatewise map v ↦ [Pv≥1/2], using one exactly centered threshold and no changing parameters;
* n+1 initial-state restrictions, each with n free distinct bits and all other coordinates specified constants, and a single output coordinate after exactly d iterations.

For the restriction indexed by t=0,…,n, the designated answer is 0 when |x|<t, C(x) when |x|=t, and 1 when |x|>t. All comparisons on these initial assignments and their trajectories are **tie-free**. Consequently

    #C = Σ_t (#restricted-trajectory-count(P,t) − Σ_{j>t} binom(n,j)).

Every bit of P is polynomial in the bit size of C, log D and N. No increase in depth, no additional free variables, n+1 nonadaptive exact count queries, and the same P in all queries. For polynomial-size fixed-depth THR circuits the reverse evaluation is also a polynomial-size depth-d threshold circuit with fixed constants. Thus an exact saving uniform over this restricted initial-state class and all polynomial widths/bit lengths transfers to the unrestricted fixed-depth threshold counting problem, up to polynomial overhead. This includes depth two. It does not prove such a saving exists, nor solve P versus NP or a circuit lower bound.

The constants are part of the oracle instance and not free variables. Unrestricted counting over all N state bits is explicitly **not** the claim. Fixing those input coordinates in an ordinary circuit maintains the n-variable measure; deleting columns of P would destroy the matrix promise. Unconditional self-dual counting can be trivial, so a purported algorithm that only accepts unrestricted all-coordinate inputs need not imply the transfer.

## Warm-up: near-uniform monotone gates at arbitrary depth

The preceding near-monotone slice compiler in this directory was for depth two. Pair each hidden gate with its complemented output; on a selected input layer (Hamming weight t) every pair has exactly one active bit. For integer affine score q, use odd residual 2q+1 and its negative. With a constant-one/constant-zero pair, the residual can be written with a zero-sum coefficient vector over complementary rails: a_j on the positive rail and −a_j on the negative, and c=Σa_j−2b+1 on the constant-one rail, −c on constant-zero. It evaluates to 2(Σa_jg_j−b)+1. Add a common large K to all coefficients and use threshold K times half the previous width. On the center slice this adds zero to the residual; outside the slice its sign dominates, yielding all zeros or all ones, which are absorbing. Include a generated constant pair in each hidden layer, not an unconstrained new variable.

For the first layer pad x with n−t fixed ones and t fixed zeros and a separate fixed (1,0) pair. Put 2a on the n free bits, zeros on the n padding positions, c1=1−2b on the fixed one and c0=−Σ2a−c1 on the fixed zero. Again the coefficient perturbation sums to zero; |x|=t is exactly the centered input slice. On any valid trajectory the output is the original bit on the center and saturated off it. This uses 2(m_i+1) gates per hidden layer, one for the output, and no additional free variables. All gates are strictly positive weighted majorities with threshold exactly one-half their total coefficient weight, all weights near common K. This alone already transfers the entire fixed-depth threshold family via the n+1 queries, without enumerating intervening gate-count layers.

## Stronger single recurrent matrix with exact two-step mixing

Represent each logical block by 4 coordinates. Let

    r = (2,−2,−1,1),   w = (1,−1,2,−2),
    enc(g) = (g,1−g,g,1−g),   in(g) = (g,0,1,0).

Both r and w sum to zero, r·w=0, and r·enc(g)=r·in(g)=2g−1. Quantizing w h coordinatewise with [coordinate≥0] gives enc([q≥0]) whenever h=2q+1. The two positive copies have different analog amplitudes but identical Boolean values. This is the crucial nonlinearity: a linear read of the analog pattern is zero, whereas the same read after exact thresholding recovers the logical bit.

Allocate B=2n+1+Σ_i m_i logical blocks: n input blocks, n padding blocks, one permanent logical constant block c, and a block for each original gate. N=4B. Each target block i has a linear read functional L_i on all N coordinates. Every four-entry block of L_i is a scalar multiple of r. For a gate with integer residual q=Σ_j a_jg_j−b, take

    L_i(v)=Σ_j a_j r·v_[j] + (Σ_j a_j−2b+1) r·v_[c].

The j blocks are preceding-layer original gates, or input blocks for layer 1. For the constant block, input blocks, and padding blocks, use L_i(v)=r·v_[c]. This choice also keeps all auxiliary blocks in the same rail invariant after the first step.

Define E by its block rows: (Ev)_[i] = w L_i(v), i.e. four rows L_i, −L_i, 2L_i, −2L_i. Its row sums and column sums are zero (respectively from sum(r)=0 and sum(w)=0). Every entry of E² is zero: any second application reads each first-step block through r·w=0. In block multiplication this holds term by term. Let H exceed the sum of absolute perturbation coefficients in every row and choose K>D H (larger as needed). Set

    M=KJ+E,  P=M/(NK),  F(v)=[Mv≥NK/2].

Every entry is positive, both row and column sums of M equal NK, all entries of P differ from 1/N by relative less than 1/D, and

    M²=NK²J + K(JE+EJ) + E² = NK²J,
    P²=J/N.

In particular all ordinary linear eigenvalues other than 1 are zero, even when the nonlinear dynamics encodes general computation. This does not say P is symmetric; a symmetric real E with E²=0 must itself vanish. No finite precision or approximate iteration is assumed.

## Initial states and proof of simulation

For query t, use in(x_j) in the n input blocks, choose any fixed padding block pattern with exactly 3n−t ones among their 4n coordinates, and initialize all remaining blocks (including c and every gate) to enc(1). Exactly n coordinates are free and distinct. The sum of all N coordinates is

    n+|x| + 3n−t + 2(B−2n) = 2B + |x|−t.

If |x|≠t, the uniform component of each affine score relative to NK/2 is nonzero in integer multiples of K; the perturbation is strictly less than K in magnitude. Thus the first iterate is the all-zero or all-one state as appropriate. These states are absorbing since the rows are positive and sum to NK; neither gives a tie.

If |x|=t, the uniform component vanishes. At time zero each input, constant, and gate block that a row reads gives r·v_[j] an odd sign, corresponding to its logical value. Padding is never read except through the uniform component. For a gate block L_i=2q+1, and for auxiliary/constant blocks L_i=1. Thus applying F yields enc(g_i) for some Boolean g_i in every block, enc(1) for c, and retains total weight N/2. The invariant therefore holds for all later iterations, with no ties. At iteration 1 every layer-one block is correct. At iteration l, the layer-l blocks are correct because their predecessor layer was correct at iteration l−1. Earlier blocks may change after use and need not be latched. Exactly d iterations suffice for the output. This establishes the stated per-assignment identity, hence the binomial-offset formula.

Ordinary circuits may be layered with positive polynomial size overhead by inserting copy gates along skip edges. If the weights are rational, clear denominators for each original gate first; strict integer comparisons use a one-unit shift. The dimension is linear in the layered gate count and n, and the explicit matrix size is quadratic in that dimension. K can be chosen with O(log D + bit length of the largest coefficient + log size) bits. D can be as large as 2^(n²) while retaining polynomial encodings.

## Why this is a broad target, not a fast SAT result

Perfect mixing of the linear operator is insufficient to infer efficient exact counting through its discontinuous thresholded iteration. A matrix can be arbitrarily close to uniform even in operator norm (each row and column absolute perturbation sum after normalization is at most 1/D), have exactly rank-one square, and still encode arbitrary depth-d threshold circuits on a specified Hamming slice. This points to a substantially simpler-looking but exponent-equivalent restricted #SAT problem. Any algorithm based only on spectral gap, perfect mixing or weight proximity must reckon with the nonlinear cancellation mechanism. It does not give an unconditional lower bound on the running time of every algorithm for this class. In particular, there may still be a breakthrough algorithm for both equivalent formulations.

## Literature and verification, 2026-12-05

The general monotone slice principle is classical; compare Austrin–Risse, [CCC 2023](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2023.31), Claim 26. The weight-vs-majority distinction is essential; see Chen–Oliveira–Servedio [arXiv:1508.03061](https://arxiv.org/abs/1508.03061) and Chattopadhyay–Mande [arXiv:1705.02397](https://arxiv.org/abs/1705.02397). The severe open SAT bottleneck is documented in Impagliazzo–Paturi–Schneider [arXiv:1212.4548](https://arxiv.org/abs/1212.4548), Bajpai et al. [arXiv:1809.05932](https://arxiv.org/abs/1809.05932), and Limaye et al. [MFCS 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2025.67). The hosted source search did not identify an exact prior theorem for the two-step-perfect-mixing, initial-state-restricted transfer. Actual Google fetch was unavailable, so novelty and priority are unresolved. This is not a claim that general recurrent threshold computation or dual-rail encoding is new.

Independent literal BigInt replay:
* centered rail construction: 160 arbitrary signed circuits depth 1–6, 919 slice queries, 97,968 assignment evaluations, 1,871,744 gate tests, 320,032 layer invariants, no ties;
* fixed recurrent perfect mixer: 84 circuits depth 1–5, 368 slice queries, 10,208 assignments, 30,264 iterations, 2,290,832 literal threshold checks, all 291,792 E² coordinates zero, and 17,376 independently multiplied full M² entries equal NK².

The companion Lean 4.36 files check eighteen generic algebraic/list/rail facts, including the cancellation underpinning the matrix square. Kernel checking reports only standard Lean axioms (propext, Quot.sound and Classical.choice on one inequality); no sorryAx or native_decide. The full arbitrary-circuit compilation, matrix construction and exact-count complexity theorem are written proofs, not an end-to-end Lean formalization. Neither a previously open conjecture resolution nor a definitive priority claim is asserted.

### Additional generic Lean operator theorem

`NilpotentQuadOperator.lean` directly defines the vector operator on arbitrary lists of blocks and coefficient rows. It proves `squareZeroGeneral` for the entire perturbation operator and `squareUniformGeneral` for the entire positive integer operator: after two applications, every output coordinate equals NK² times the sum of the original coordinates when the input and output have N=4B coordinates. This is a generic list-level proof, independent of the finite matrix fixtures. The latter theorem uses the parenthesized integer expression K·(4B·(K·sum(v))) and ordinary associativity. Twelve further theorems pass the kernel/axiom check, no sorryAx. The complete circuit-to-matrix reduction is still written rather than entirely formalized.
