# The exact complex border ranks of all order-five Latin-square tensors

Every order-five Latin-square structure tensor has complex rank **and** complex border rank either **5** (cyclic isotopy class) or **8** (the other isotopy class). In particular, the [eight-multiplication transform](PROOF.md) for the exceptional loop is optimal as a *single-coordinate bilinear decomposition*, even allowing limits of smaller decompositions. This does not bound the rank of tensor powers from below by 8^d or establish any lower bound for the full witness-search problem.

An isotopy permutes the three tensor bases independently, so it preserves both ranks. The [McKay–Wanless data](https://users.cecs.anu.edu.au/~bdm/data/latin.html) document the small Latin-square census; for this order we also repeat the whole enumeration. With first row and first column fixed to 01234, backtracking over the remaining permutation rows gives 56 possibilities. Starting from the cyclic table and the exceptional table in [the transform](PROOF.md), pick the first row and permute the columns; the symbol permutation is then forced by the prescribed first row, and the remaining row order is forced by the prescribed first column. The resulting two sets have 6 and 50 elements respectively, are disjoint and exhaust the enumeration. The cyclic case has the rank-five Fourier decomposition, and rank at least five by the independent rows of its first-mode flattening.

## A projected tangency certificate for the exceptional class

Project the first mode of the exceptional 5×5×5 tensor onto the first four row coordinates, obtaining a 4×5×5 tensor S. Projection cannot increase border rank. Let A, B, C be its three mode spaces; denote its first-mode contractions by S(a,β) in C and S(a,γ) in B, for a in A*, β in B*, γ in C*. Form the quadratic [Doležálek–Michałek tangency flattening](https://arxiv.org/html/2602.12762v1#S3), the following map on alternating domain vectors:

```
Λ³ A* ⊗ B* ⊗ C* → A* ⊗ B ⊗ C
(a₁∧a₂∧a₃)⊗β⊗γ ↦ Σσ sign(σ) a_{σ(1)} ⊗ S(a_{σ(2)},γ) ⊗ S(a_{σ(3)},β).
```

The relevant rectangular bound can be seen directly. In a decomposition into q pure terms v_i⊗w_i⊗z_i, two tensor factors are contracted in the sum. For an ordered pair (i,j), the first output factor is the contraction of the three-form with v_i,v_j, hence lies in their common annihilator. When they are dependent, including i=j, the entire contribution is zero by alternation. Otherwise that annihilator has dimension 2, and the other two output factors are fixed lines spanned by w_i and z_j. The matrix rank is therefore at most 2q(q−1); its defining minors are polynomial, so the same bound holds for border rank q, including arbitrary complex degenerations. For q=7 the bound is 84.

Both matrix dimensions are 100. To build its column for (s₁<s₂<s₃,b,c), take the six signed permutations (x,y,z) of that triple. Each puts its sign in the row (x, inverse_row_y(c), table[z][b]). Integer elimination modulo 101 returns 85 pivots, so an integer 85×85 minor is nonzero and complex rank is at least 85. Thus border rank is at least 8. The explicit five Fourier terms plus three corrections give rank at most 8, proving both equalities. The asymmetric projection is important: on the original 5×5×5 tensor the corresponding bound at q=7 is 126, already larger than the 125-dimensional codomain.

Run `python verify_rank.py` for the exhaustive isotopy classification and exact prime-field certificates. The same 85 pivots are obtained modulo 103, and the projected cyclic control obeys the rank-five bound. Run `python verify.py` for the upper decomposition and coordinatewise search controls. No Lean verification or result on arbitrary higher-dimensional alphabets is asserted.
