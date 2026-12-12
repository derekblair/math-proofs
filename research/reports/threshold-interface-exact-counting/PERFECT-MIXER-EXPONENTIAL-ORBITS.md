# Perfect linear mixing does not bound nonlinear periods

The two-step mixing compiler above also conjugates *any synchronous integer threshold network* on m logical bits to the invariant balanced quad-rail subspace of a positive doubly stochastic matrix P of dimension 4(m+1), with P²=J/N and each weight arbitrarily close to 1/N. In this variant there are no input/padding blocks: every logical state uses enc(g), and a single permanent constant block uses enc(1). The same block read and write construction works for arbitrary directed feedback, not just layer dependencies. Thus each step of the original Boolean network is simulated by exactly one thresholded step. All comparisons on the encoded state space are exactly tie-free.

## Explicit exponential orbit with polynomial-bit weights

For n≥1, use 3n logical bits: X_0,…,X_{n−1} (least significant first) and two flag vectors A_i,B_i. In parallel update

    X'_i = [A_i+B_i ≥ 1],
    A'_i = [Σ_{j<i} X_j − (i+1)X_i ≥ i],
    B'_i = [(i+1)X_i − Σ_{j<i} X_j ≥ 2].

For 0≤s=Σ_{j<i}X_j≤i, A_i is 1 precisely when X_i=0 and s=i. B_i is 1 precisely when X_i=1 and s<i. They are disjoint. Their OR is the incremented bit, including i=0: A_0 is NOT X_0, B_0 is constant false. Write H(x) for the entire flag vector. Then X(t+2)=X(t)+1 modulo 2^n. Initialize X=0, flag vectors H(2^n−1), which are both zero. At time 2j state is (j,H(j−1)) and at time 2j+1 it is (j,H(j)), using arithmetic modulo 2^n. This follows directly from applying the parallel update twice. For a fixed j the two flag vectors differ, since their OR vectors encode j and j+1 respectively. States with distinct j have distinct X. Hence the initial state has minimal period **exactly 2^(n+1)**, with no transient.

Apply the quad-rail conjugacy with dimension N=12n+4. This yields an explicit positive rational doubly stochastic matrix with exact two-step ordinary mixing P²=J/N, arbitrarily near uniform, whose deterministic coordinatewise half-threshold iteration has an orbit of period 2^((N−4)/12+1). The counter's original integer weights are at most n, so choosing closeness D=2^(poly(n)) still gives polynomial bit length. This proves no polynomial bound on nonlinear period or convergence can follow just from the ordinary two-step perfect-mixing equation, strict positivity, or arbitrarily strong spectral contraction. It is not a claim about symmetric matrices, actual floating-point implementations, or a computationally universal fixed-size matrix.

## Verification

Literal replay: all periods n=1…15, including a full positive matrix evaluation at each of 1,020 steps for n≤8, and 130,048 further exact sparse logical steps with the proved block conjugacy; 5,636,104 logical gate evaluations; 15,216 perturbation square entries independently zero. Every tested full orbit returned exactly to its initial state with no earlier repeats. The companion Lean file checks the flag identity for arbitrary integer i,s, bit X_i, the binary-word bound, increment length, wrap versus non-wrap, and exact modulo-increment identity for arbitrary lists. The generic matrix operator square is separately kernel checked. The full periodic-orbit induction and embedding are written proofs, not completely formalized.

Classical symmetric threshold dynamics can only have periods 1 and 2 (Goles–Olivos, [1980](https://doi.org/10.1016/0012-365X(80)90121-1)); general positive and almost symmetric networks may have long cycles (Goles–Martínez, [Neural Networks Dynamics](https://doi.org/10.1007/978-3-642-76153-9_11)). These do not require exact P²=J/N. The square-zero perturbation requires asymmetry. Hosted literature search found no exact antecedent for this additional perfect-mixing restriction; genuine Google access and priority remain unresolved.
