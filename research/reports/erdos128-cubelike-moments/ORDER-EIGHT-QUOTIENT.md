# The order-eight gap: rounding, a genuine obstruction, and a repair

This is a written partial advance on the abelian exponent-eight case of
Erdős #128. Neither exponent eight nor the unrestricted conjecture is closed.
No Lean or independent verification is claimed.

## Two whole-fiber halves

Let G be a finite abelian group of exponent dividing eight, S a symmetric
sum-free subset not containing zero, N=|G|, and α=|S|/N. Suppose a character
of order eight attains the least **normalized** adjacency eigenvalue λ of
the Cayley graph, and let π:G→Z/8 be its quotient. Put K=ker π and let
a,b,c,d,e be the fractions of the K-fibers occupied by S in residues
0, ±1, ±2, ±3, 4 respectively. Replacing the character by a Galois
conjugate if necessary to compare it with its third power, leastness
gives d≥b. With this labeling,
    
    L = 8(α+λ) = 2(a+c)+(2+√2)b+(2−√2)d.

For a four-element residue set T, the half π⁻¹(T) has normalized edge
count 1/128 times Σ_j |T∩(T−j)|·|S∩π⁻¹(j)|/|K|. In particular
T={0,1,2,3} gives numerator A=4a+6b+4c+2d, and
T={0,2,4,6} gives B=4a+8c+4e. The target numerator is 64/25.
Each generator s gives disjoint S and S+s; hence every positive
fiber j imposes x_k+x_{k+j}≤1, where x is the full eight-fiber profile.

If d>1/2, a=0 by shifting inside fiber 3 using fiber 0 and c=0 by
shifting between fibers 3 and 5 using fiber 2. If b=0 then A=2d≤2.
Otherwise d+e≤1 from the fiber-1 shift between fibers 3 and 4, so
B=4e<2. Thus this entire region is sparse without any spectral bound.

For d≤1/2 the exact identity is

    A = 2L + (2√2−2)(d−b).

This proves the full 1/50 conclusion when
α+λ≤(89−25√2)/400 ≈ 0.134112. Under the weaker α+λ≤7/50
stated by [Cai–Chen–Zhang](https://arxiv.org/abs/2610.14503),
failure of A and B requires d≤1/2 and d−b>4(1+√2)/25.
The sharper generic upper bound yielded here in the 7/50 regime
is (56/25+√2−1)/128 ≈ 0.020736, not 1/50.

## Index-two repair from an additive fiber

Assume d>1/4, c>1/4, and 2d+c>9/8. The sumset
S₃+S₃ lies in fiber 6 and avoids S₆. Apply
[Kneser's addition theorem](https://arxiv.org/abs/1303.3539)
inside K after identifying fibers with translates of K. If H
is its stabilizer, the inequality |S₃+S₃|≥2|S₃|−|H| shows
|H|>(1/8)|K|. Index one is excluded by nonempty S₆. If the index
is four, S₃ meets at least two H-cosets since d>1/4, so the
full Kneser inequality |S₃+S₃|≥2|S₃+H|−|H| gives at least
3|K|/4, contradicting c>1/4. Therefore H has index two in K,
and S₃ lies in one H-coset: if it met both the same full
inequality would exceed |K|.

The order-eight quotient splits: any lift of 1 has order eight,
so G/H ≅ C₈ × C₂. Twist the second coordinate by first-coordinate
parity so S₃, and by symmetry S₅, lie in second coordinate 0.
As d>1/4, the sumsets S₃+S₃ and S₃+S₅ fill their respective
H-cosets, by two subsets of an H-coset of sizes summing to >|H|.
Thus S₂,S₆ and S₀ lie in second coordinate 1. Since c>1/4,
S₂+S₂ fills the coordinate-0 coset of fiber 4, so S₄ also has
coordinate 1. Finally S₃+S₆ fills the coordinate-1 coset in fiber 1,
so S₁ and S₇ have coordinate 0. Every generator has odd total
parity in C₈ × C₂. The character of total parity gives an exact
independent half.

In particular the 7/50 spectral input closes the slice a=b=0:
if neither whole-fiber construction worked, then
c>16/25−d/2≥39/100 and
2d+c>16/25+3d/2>9/8 by the lower bound on d above.
The index-two repair then applies.

## Why quotient-only rounding cannot finish the job

In C₈ × F₂⁵, occupy 13 of the 16 odd-parity points in each of
fibers 2 and 6 (use the same set), all 16 even-parity points in
fibers 3 and 5, and 5 odd-parity points in fiber 4. Let other
fibers be empty. Here the parity means any fixed nonzero binary
linear functional. The connection set is symmetric and sum-free,
as it lies entirely in the odd total-parity coset. Yet the best
of the 70 whole-fiber halves has edge fraction 21/1024>1/50.
The least eigenvalue of the eight-fiber compression occurs
at order eight, with α+λ_compressed=(29−8√2)/128<7/50.
The true least eigenvalue is –α, attained by the unobserved binary
character. Thus this is an actual counterexample to the sufficiency
of the *projected* spectral check plus whole-fiber cuts, not a
counterexample to the sparse-half conjecture or to an assumption
that the character was globally least.

Run `node check-order-eight-quotient.mjs`. The replay tests
270,534 exact scalar grid profiles, including 122 residual
a=b=0 instances covered by the index-two inequalities, and
all 70 halves in the explicit obstruction. All radical
comparisons in the replay reduce to integer signs and squares.

The remaining target is to handle profiles not triggering the
index-two repair, using several quotient projections or spectral
constraints on the residual characters, not more cuts on a
single cyclic quotient.
