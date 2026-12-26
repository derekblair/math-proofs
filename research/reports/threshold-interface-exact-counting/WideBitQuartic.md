# Deterministic exact wide-bit counting for a quartic split with additive templates

This is an exact algorithm for a specified structured class. It is not
an exact algorithm for arbitrary dense weighted quartic PTFs or for
arbitrary THR∘THR. The speedup is on the exponent of brute-force time.
All inputs and outputs are binary integers; weights can have a
polynomial number of bits (not merely polynomial magnitude).

## 1. Split and theorem

Let x,y be nearly equal outer blocks of a total of n−s Boolean variables,
and let z contain s free variables. Suppose the score has the form

    F(x,y,z) = h(x,y) + Σ_{i=1}^r [one-side bit] · [other-side integer].

Both factors may depend on z, and the bit may be on either side for
each term. They have polynomial-time evaluators; there are r≤poly(n)
factors and polynomially many bits per integer. The outer table h is
computable in polynomial time per entry. Assume that there are K
additive templates A_j(x)+B_j(y) for h: an assigned label j(x,y) gives
the exact value at covered pairs. Assume the A/B tables and tags can
be prepared in (K+1)2^{n−s} poly(n) time. An optional E exceptional
outer pairs can be left uncovered.

For s≥log n and

    s ≤ c · n / (sqrt(r+2) · log^8(n+2))

with a sufficiently small constant (fixed polynomial bit bounds),
there is a deterministic algorithm for the exact count of F≥T in

    (K+1) 2^{n−s} poly(n) + E 2^s poly(n).

The same method works for a fixed number of simultaneous comparisons
with a shared template index (use a fixed Boolean function of their
base polynomials, and sum their factor counts for the degree bound).

Templates need not be a list of globally distinct values. If each
row of h has at most K values, the j-th value in each row is A_j(x)
and B_j(y)=0. There may be exponentially many values across rows.
Sorting the outer table finds these labels within the stated cost.
Keeping only the most frequent K values in each row gives exactly
the exception tradeoff in the theorem. The answer is the sum of
the inner counts selected by the tags, not a sum over every
template on every outer pair.

**Quartic case.** For any multilinear degree-four polynomial,
allocate every monomial with at most one x variable or at most
one y variable to a chosen one-variable (or empty) group. The remaining
monomials have precisely two x and two y variables and no z. They
form h. The first part needs at most |x|+|y|+2 separated factors.
This is the [Alman–Chan–Williams](https://arxiv.org/abs/1608.04355)
quartic split. Only the biquadratic part h needs the template condition;
all other terms may be dense and have arbitrary signed polynomial-bit
coefficients. For r=O(n), K≤2^{s/2} and E=0, this gives a saving
soft-Ω(sqrt(n)) in the exponent. For h of polynomial range width the
condition holds with polynomial K even if the other coefficients are
exponentially larger. A template can also absorb very large outer
additive trends without increasing K.

## 2. A low-degree small-seed polynomial for one exact comparison

Fix one template, inserting its two terms into the separated sum.
The threshold is now the same fixed integer T at every outer entry
in its computation. Shift each signed term b·v by a uniform known
H≥|v|. The bits of H+b·v are those of H+v if b=1 and those of H
if b=0, so each bit has a degree-two Boolean polynomial in
separated features (select b times the remote bit, plus
(1−b) times the corresponding fixed bit of H). Shift T accordingly.
An out-of-range constant threshold is immediate.

Use a radix Q=2^b>r+3 with b=O(log n), chosen larger than the
number of nonnegative summands plus one. Add a fixed complement
offset Q^L−T' so acceptance is the final carry being positive
as in [RadixCarryReduction.md](RadixCarryReduction.md). The raw
digit s_j is the offset digit plus a sum of b powers of two
times popcounts of O(r+2) bits. In each bit column, replace its
vector of possible exact-count indicators by small-randomness
probabilistic polynomials over F_2. Equality to k is the product
of two thresholds. [ACW Theorem 1.1](https://arxiv.org/abs/1608.04355)
gives degree soft-O(sqrt(r+2)) and polylog(n) seed bits at inverse
polynomial failure. The same seed can serve all columns and
targets; independence is not needed for the union bound.

Adjacent raw digits determine generate and propagate exactly.
Their arbitrary local truth tables can be summed over the
disjoint patterns of the at most 2b popcounts. A local flag is
thus a sum of at most (r+3)^{2b} products of at most 2b exact
count indicators. This is quasipolynomial enumeration and the
degree remains soft-O(sqrt(r+2)). On the event that all the
polynomially many primitive indicators are correct, every
local truth-table value is exact. The global decision is a
disjoint sum: a positive baseline terminal quotient, or a
zero terminal quotient with a last generate followed only
by propagates. Replace each branch conjunction by a
probabilistic AND of degree O(log n) and polylog(n) seed bits.
For an explicit seed construction, label coordinates by j
and choose u,v over a binary extension field of size at least
four times the number of coordinates. Use mask bits
lambda(u v^j) for a fixed nonzero F_2-linear functional lambda.
For a nonzero failure vector, the polynomial in v of its
coefficients vanishes on at most one quarter of v values;
otherwise the masked parity is uniform. Taking O(log n)
independent factors 1−(masked parity of failures) gives inverse
polynomial failure. Share seeds across branch gates if desired.
Union bound all primitive and branch errors for one fixed
input to get at most 1/10. Substitute the degree-two bit
selectors. The base sampled polynomial P has degree
soft-O(sqrt(r+2)), acts on polynomially many separated bits
for each fixed z, and uses R_0=polylog(n) random bits.

There is no product through all the original weight bits in
this degree bound. Bit width enters the number of local sites
and features, hence the polylogarithms and polynomial input cost.

## 3. Exact deterministic aggregation, not counting only modulo two

Take an odd number ell=O(s+1) of independent base seeds and
majority-amplify so for each fixed input error is at most
2^{-s-3}. Enumerate all seed tuples, with R=ell R_0 bits.
No expander construction is needed: this seed enumeration is
spent in the monomial count, not as a factor on the whole
outer matrix. Average over those tuples and sum over z.
The absolute error in the resulting inner count is at most
2^s·2^{-s-3}=1/8, including when the true count is zero.

The finite integer Walsh spectrum expands the amplifier:
for ell bits v_i,

    2^ell MAJ(v) = Σ_a c_a (1−2 parity(Σ_i a_i v_i)),
    c_a = Σ_v MAJ(v) (−1)^{a·v}.

All c_a are integers, possibly negative. For exact extraction
modulo 2^b' use the integer polynomial

    L_b'(u) = 1 − (1−u)^b' Σ_{j=0}^{b'−1} binom(b'+j−1,j) u^j.

If u is odd the prefactor is zero modulo 2^b'. If u is even,
the truncated inverse series cancels 1 modulo u^b', hence
modulo 2^b'. In both cases L_b'(u) is parity(u) modulo 2^b'.
Its degree is at most 2b'−1. This is an explicit
Beigel–Tarui-style modulus amplifier. Lift the base polynomials
to integer-coefficient polynomials before applying it.

Choose b'=R+ell+s+2. Sum the scaled Walsh numerators over
all z and seed tuples in ONE polynomial before evaluating.
The true nonnegative numerator is below 2^b', since each
amplified bit is 0 or 1. Thus its residue identifies it exactly
despite intermediate negative coefficients, and division by
2^{R+ell} followed by nearest-integer rounding yields the exact
inner count. This uses the deterministic probabilistic-rank
counting architecture of [the MFCS 2025 3-PTF work](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2025.67);
the different part here is the wide-bit carry and the tagged
quartic split. The rounding proof uses absolute error.

Total degree after the modulus lift is
soft-O(s sqrt(r+2)); the number of monomials is bounded by

    2^{s+R+ell} · (poly(n))^{O(b' sqrt(r+2) polylog n)}.

For the stated s and sufficiently large n this is below
2^{0.05(n−s)}. Constructing and expanding uses a similar
bound (unroll the polynomial-size descriptions and squash
identical Boolean variables). All arithmetic for coefficients
can be performed modulo 2^b'. Each monomial is a product of
an x-only bit product and a y-only bit product, so one
rectangular matrix multiplication computes the outer table
for a template in 2^{n−s} poly(n) field operations. Use an
ordinary prime field larger than the number of retained summands
times 2^b', after taking each coefficient's nonnegative residue,
then recover integer entries exactly. Such a prime can be
found by deterministic primality testing in a range of size
2^{o(n)} (or at most 2^{0.1n} with fixed constants), or CRT with
small primes can be used. Numbers have polynomial bit length.
Select the appropriate tag per outer pair and directly count
uncovered pairs in E2^s poly(n). This proves the deterministic
exact running-time claim. No low-degree approximation is used
as an unchecked estimate of the answer.

## 4. Why the template restriction is real

Even a rank-one h matrix can require exponentially many
additive templates. Take h(x,y)=a_x b_y with all a_x distinct
and all b_y distinct. An additive template holding on all four
corners of a rectangle implies (a_x−a_x')(b_y−b_y')=0,
a contradiction. Its equality graph is therefore C4-free.
On N distinct rows and N distinct columns, pair-counting gives
O(N^{3/2}) entries per template, so Ω(sqrt N) templates are
needed. In fact one can realize distinct a values as
Σ_{i<j} 2^{index(i,j)} x_i x_j on |x|≥2, and similarly b:
this h is a genuine (2,2) term of polynomial-bit length.
This is a limit of the additive-template promise, not a
lower bound for exact counting or a proof that another
factorization cannot handle the same input.

For baseline context, the [2019 PTF paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2019.8)
uses unrestricted coefficient-vector memoization, and the
[2025 paper's comparison](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2025.67)
records general single d-PTF memoization savings of
soft-Ω(n^{1/d}). The bounded-weight dense MAX-4 decision result
in ACW is a different task. No assertion of best known on any
overlapping weighted exact subclass or of priority is made.

## Verification

`node wide-bit-quartic-replay.cjs` independently checks signed bits,
carry cases on literal quartics, dynamic template selection, odd/even
modulus stretching, the integer Walsh identity, and exact rounding
over fully enumerated small seeds. It checks 3,162 tagged inner inputs, 42,080 literal quartic inputs,
1,893,213 conjunction draws, 5,000 parity lifts, 682 Walsh identities,
and 25 exhaustive rounding batches. The toy carry evaluation uses
actual column popcounts and separately tests a sampled integer AND;
it does not implement the asymptotic small-seed compiler or
fast rectangular multiplication. `lean WideBitQuartic.lean`
kernel-checks the bit selector, sampled conjunction invariants,
monomial factorization and the additive rectangle obstruction.
The full running-time proof and coefficient-lift theorem are written.
Unrestricted exact THR∘THR and P versus NP remain open.
Dec. 4 primary-source check; no actual Google priority claim.


## 5. Factorized tags remove the template-count factor from the outer product

Suppose the mutually exclusive tag masks have known integer
separations
`chi_j(x,y)=Σ_i f_{j,i}(x)g_{j,i}(y)`, each with 0/1 values.
Use the same R, ell, and b' (pad seed spaces if necessary) for
all template computations. Multiply each scaled numerator
polynomial by chi_j and **sum before** matrix multiplication.
A monomial column for template j is replicated once per
separated tag component, multiplying its two side features
by f and g. The final outer entries are the scaled numerator
for the one selected template, or zero for an uncovered pair.
Their error bound and modular recovery are unchanged, even with
signed tag factors. Reduce side factors modulo 2^b' as well
and choose the field bound for three residues times the total
inner dimension (coefficient and two side factors).

If the total separated tag length is at most 2^{0.10(n−s)}
and all side factors have polynomial-time evaluators and
polynomial bit length, the inner dimension is below
2^{0.15(n−s)}, inside the stated Coppersmith bound. There is
one 2^{n−s} poly(n) multiplication/rounding pass, plus the
same exception cost. The many template builds and feature
tables have smaller exponents: each nonzero-template build
costs at most 2^{0.05(n−s)} poly(n), and all individual
factor values can be evaluated on each outer side and on the
columns actually used. Drop identically-zero tags if needed
so the count of compiled labels is at most the total tag
length. A single field or enough small CRT primes works for
the combined masked product.

For example, take the hard (2,2) score h=a(x)b(y) where a(x)
depends on a designated O(n^{2/3})-bit portion of x and b is
any binary-encoded quadratic in y. There can be
2^{Theta(n^{2/3})} distinct values of a, far too many for the
separate outer-multiplication theorem. Give one rank-one tag
for each assignment to that portion of x. Each tag picks
the corresponding value times b(y). These tags fit within
the combined rank budget, enabling the same
soft-Ω(sqrt(n)) saving; the rest of the quartic score is
unchanged. This does not cover arbitrary (2,2) terms whose
tag ranks or total lengths are large.

`node wide-bit-tagged-replay.cjs` independently checks the
fused product with signed factors, modular residue recovery,
and rounding in 180 fixtures, 9,357 outer entries, and
11,244,302 rank contributions. The exact fast-matrix running
time is a written consequence of the rank bound, not benchmarked.

