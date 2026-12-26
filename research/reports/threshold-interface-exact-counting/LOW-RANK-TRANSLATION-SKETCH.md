# Deterministic CAPP by compressing all translated score tests

**Theorem.** Let C(x)=F(T_1(x),…,T_h(x)), where the T_i are signed rational affine threshold tests on n uniform Boolean bits, ties accepted through a fixed ≥ convention, and F is any explicitly computable Boolean circuit on their outputs. Let W be the coefficient matrix of the h affine tests, q=rank_Q W, and I the full bit description length including the listed input sites. For rational 0<ε≤1, there is a deterministic additive-ε CAPP algorithm in time (I/ε)^{O(q+1)}. It returns an estimate by actually constructing a small additive score sample and, in the proof, approximates all translations simultaneously. The exponent depends on score rank q rather than the number of bottom gates h. This handles THR∘THR as a special top circuit, but does not assume all dense threshold circuits have low rank.

**Automatic slice guarantee.** With a sufficiently large fixed integer constant in λ=⌈C log₂((I+2)/ε)⌉, the same proof gives running time poly(I,1/ε)·2^{n−Δ}, where
```text
Δ = max_{J⊆[n]} (|J| − λ rank_Q(W restricted to columns J)).
```
The maximizing set can be computed in polynomial bit complexity. A nontrivial speedup requires genuine column concentration; generic full-rank matrices can have Δ=0.

## 1. The finite range oracle, with exact ties

Factor W into h linear tests on q rational score coordinates, by choosing independent columns and solving for the other columns. This produces integer or rational data of polynomial bit size by elementary exact linear algebra. Write the feature sum as Y=Σ_j v_j x_j and let f(y) denote the composed Boolean test. We will approximate the expectation of f(Y+a) for every translation a in R^q. No smoothness, margins or random rounding of coefficients are assumed.

For a finite list of M score points, enumerate all traces of the ranges {y : f(y+a)=1} on the list. For every point y and bottom gate k form the affine hyperplane in an auxiliary variable (a,t) in R^{q+1} at which that gate's score on y+a, plus t, is zero. Those hM hyperplanes cut parameter space into at most (1+hM)^{O(q+1)} open cells. Every true trace including ties is realized by one such open cell: for fixed a take sufficiently small positive t, turning all ties into positive scores without changing any strict sign on the finite list. Cells from other t are harmless extra tests. Constant gates can be evaluated directly. A strict threshold convention can be encoded using a non-strict test and negation before this construction.

For a concrete deterministic enumeration, add hyperplanes one at a time and maintain the feasible strict sign vectors. A strict rational system is feasible iff adding a common slack u with 0≤u≤1 admits u>0 at an LP optimum. Split each cell by the next sign with two rational feasibility/optimization calls. The standard arrangement count follows by induction: inserting a hyperplane can split at most the number of cells in its induced arrangement of dimension one lower. Each terminal sign vector evaluates the fixed Boolean top circuit on each score point. This gives the claimed oracle without numerical perturbations. The replay instead uses independent exact rational planar sweeps and includes boundary strata directly.

## 2. Deterministic paired reduction

Given an equally weighted multiset of 2K points and a finite family of R traces, pair the points arbitrarily. Choose one point per pair. For a trace A, let D_A be its chosen count minus its discarded count. A mixed pair contributes ±1; uniform random choices have expectation zero, and unmixed pairs contribute zero. The empirical probability error equals |D_A|/(2K).

For a rational local error δ∈(0,1], set L=1+δ and t=⌈2Kδ⌉. Consider the nonnegative potential
```text
Σ_A (L^{D_A-t} + L^{-D_A-t}).
```
For m mixed pairs its expectation per summand is L^{-t}((L+L^{-1})/2)^m. Since log L≥δ/2, log L≤δ, and cosh(z)≤exp(z²/2), the total initial expected potential is at most 2R exp(−Kδ²/2). Choose K with K=O(δ^{-2}(q+2) log((h+2)(q+2)/δ)) and a sufficiently large absolute constant so this is <1 for the oracle on 2K points. In particular log R=O((q+1) log(1+hK)) by the arrangement bound. This choice is polynomial in (q,h,1/δ), not exponential in h. At each pair compute both conditional expected potentials exactly using rational arithmetic (integer exponents bounded by O(K)); choose the lower one. The potential stays below one. Thus each |D_A|<t, which by integrality implies |D_A|≤2Kδ. This handles repeated points and arbitrary sign patterns.

The finite-range sampling principle is classical (see [Matoušek, Approximations and Optimal Geometric Divide-and-Conquer](https://www.sciencedirect.com/science/article/pii/S0022000085710185)); the paired derivation here gives explicit exact rational choices for this translated family. [Gopalan–Klivans–Meka's prefix-cover work](https://proceedings.mlr.press/v23/gopalan12.html) treats Boolean functions of a small number of halfspaces via a different, learning-oriented construction. No priority claim is made.

## 3. Transport the approximation through independent additions

Start with K copies of the origin. For each j, form the 2K-point multiset containing the current points and their translates by v_j, and compress it with δ=ε/n (if n=0 simply evaluate). Let P_j be the exact score law of the first j bits and Q_j the constructed sample law. Before compression, adding the next independent bit averages two translated expectations, and therefore does not amplify their uniform error. Compression incurs at most δ on every translation by the finite oracle and paired rule. Induction gives
```text
sup_a | E_{P_j} f(Y+a) − E_{Q_j} f(Y+a) | ≤ jδ.
```
Read the estimate at a=0. Numerators and denominators of all score coordinates have polynomial bit complexity; the conditional expectations have polynomial bit complexity in K and the local error denominator; the oracle size and all comparisons stay within (I/ε)^{O(q+1)} overall.

A product law with explicit rational nonuniform bit probabilities uses the same recursion with weighted 2K-point clouds instead. One can replace paired reduction by sampling K independent draws from the exact finite weighted cloud and derandomizing the two-sided potential with exponent centered at Kp_A. Rounding each failure threshold outward to the next integer avoids rational powers, and all conditional estimates remain rational. The same error recurrence follows from averaging with the two given probabilities.


The weighted version also supports a finite-state source. In a layered Markov DAG with explicit rational edge probabilities summing to one at each state, give each edge a q-dimensional additive shift. Track the exact mass of each intermediate state and compress its conditional score law after each incoming weighted mixture. If terminal states have different top tests, use the union of their translated range families; the log trace count only gains the log of the number of tests (and the total halfspace list is part of I). The error measure is the sum, over states, of exact state mass times the uniform translated error of its conditional sketch. Propagating a mixture with translations increases this measure by at most zero before compression, because outgoing probabilities sum to one; compression adds at most δ per layer after summing state masses. Thus the algorithm also applies to any such explicit finite-control additive source with a polynomial number of states, including a bounded-width read-once branching process. This is not a method for compressing the score distribution of a general circuit with unrestricted state.

## 4. Optimize the subcube and certify near-low-rank surrogates

After conditioning on x outside J, the remaining matrix is W_J and only the offsets change. Uniformly average all 2^{n−|J|} estimates; no amplification of additive error is needed. If the sufficiently large fixed λ absorbs the rank exponent above, the cost has the displayed Δ form up to polynomial factors. The objective λ rank(W_J)−|J| is submodular, and exact rational rank is a polynomial-time value oracle. Use polynomial-time submodular minimization, e.g. [Iwata–Fleischer–Fujishige](https://arxiv.org/abs/math/0004089), to choose J. In matroid terminology, this is the deficiency objective for a λ-fold union of the column matroid. This provides a quantitative automatic guarantee, rather than requiring the user to supply a favorable variable set.

The theorem also certifies some full-rank near-low-rank matrices. On centered signs X∈{−1,+1}^n, suppose a supplied low-rank surrogate has row residual r_i in score i after offsets are matched. For any positive t_i, a label difference implies |surrogate score_i|≤t_i or |r_i·X|>t_i. Approximate the first event by the same rank-one technique using two closed halfspaces, and bound the second by 2 exp(−t_i²/(2||r_i||₂²)), zero for a zero residual. A union bound over i plus low-rank estimate tolerance certifies the original CAPP error, regardless of top circuit sensitivity. This is a certificate from a proposed approximation, not a guarantee that arbitrary matrices have good surrogates.

## Replay and limit

Run `node replay-low-rank-translation-sketch.cjs` from this directory. Direct finite checks cover 36 rational planar or line arrangements, 37,632 paired-range units, 12 complete convolution-reduction runs, 1,748 independent total-translation trace comparisons against enumeration of all true input scores, and exact tie behavior. The broad algorithm is a written proof with these independent exact finite replays, not an end-to-end Lean formalization. It does not imply a lower bound for unrestricted THR∘THR because it need not accelerate generic dense matrices.
