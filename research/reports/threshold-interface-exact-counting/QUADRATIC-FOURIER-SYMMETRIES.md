# Exact XOR periods of dense quadratic threshold labels and scores

Let S(x)=Σ_j c_j F_j(x) on n Boolean inputs. Each F_j is a specified Boolean function of at most q arbitrary dense quadratic threshold gates with real coefficients and strict or weak comparison. There may be polynomially many terms with signed real weights. In particular a single term may be a Boolean label; an explicitly supplied low-degree polynomial representation of a wide Boolean top also fits, counting each monomial as a term. Boolean tops must be directly evaluable in polynomial time in the input encoding.

There is a deterministic algorithm recovering the entire Walsh support span of S and hence its XOR-period space. For fixed q it takes poly(input)·2^((1−γ)n) operations for a positive constant γ. For growing q, write Λ=(q+1)² log(q+2). When Λ² log n=o(n), it takes poly(input)·2^(n−Ω(n/Λ²)). There is no sparsity, minimum nonzero coefficient, or rank assumption for **discovery**. The arithmetic model allows exact comparisons and arithmetic on real scores, as well as the bounded-integer model for the thin-product backend. Polynomial-bit rational instances fit bit-cost random access with polynomial overhead: clear denominators for each polynomial test, and note that weighted aggregates use outer weights, integer counts and at most their pairwise products.

If a Boolean output is represented directly by S, these are its actual label periods. A further poly(input)·2^dim W evaluation of quotient representatives gives its exact count, or the exact count of S≥T, with fiber multiplicity 2^(n−dim W). The final threshold in a general wide weighted sum is not covered by the **label** guarantee.

## Exact energy

Reuse the Walsh-span recovery in FOURIER-SCORE-SYMMETRIES.md. For a prefix frequency a of length k and direction v=(v_P,v_Z), put G_a(z)=Σ_y (−1)^(a·y)S(y,z), with y the prefix bits. The energy in the frequencies extending a and having inner product 1 with v is 2^(n−k−1) times
```text
 Σ_z G_a(z)^2 − (−1)^(a·v_P) Σ_z G_a(z)G_a(z⊕v_Z).
```
For k=n the factor is 1/2 and the suffix is empty. To recover a missing active frequency, probe a basis of the orthogonal complement of the already found span for nonperiod directions using k=0. For any failed direction v, maintain positive energy while extending the frequency prefix bit by bit. The resulting frequency lies outside the current span. At most n such discoveries suffice.

## Short prefix: one duplicated block

Square and cross-correlate by taking two independent copies of the k prefix variables and one common suffix, giving n+k Boolean variables. Expand the product over pairs of terms, so each evaluation is a Boolean function of at most 2q tests. The second term uses a fixed XOR flip in the suffix, an affine Boolean substitution preserving degree. There are no equations coupling the two independent prefixes.

Split the n+k coordinates into three nearly equal bags. A dense quadratic score has an exact decomposition into three pair tables: each monomial depends on at most two bags, so charge each to one pair table containing those bags; route one of the tables into the outer-pair threshold. Restrict each bag's list by its parity on the duplicated-prefix character. Each of at most eight parity combinations has constant sign. Pad the three lists to N=2^ceil((n+k)/3), retain only actual outer pairs, and add one unary test on the inner color for validity. Subtract counts for negative parity combinations. Thus the two correlations reduce to deterministic all-edge counts for at most 2q+1 tests, times a polynomial number of term pairs.

The deterministic [joint exact quadratic count](DETERMINISTIC-LANDMARK-REAL-COUNTS.md) takes poly(input)·N^(3−δ), for a sufficiently small δ=Ω(1/Λ) in its active regime. Take δ≤1/2 to cover the N^2.1 setup, pair-table construction and output. The resulting cost is poly(input)·2^((1−δ/3)(n+k)+O(1)).

## Long prefix: tiled inner subtotals

Put t=min(k,floor(n/3)) prefix bits in the inner bag. Split the n−t remaining bits into two near-equal outer bags; both contain at least t bits. Tile each outer list into lists of length 2^t, keeping every outer assignment exactly once. There are exactly 2^(n−3t) tile pairs. At each tile and for each term, use two all-edge counts, one for each inner parity, implementing the restriction by a unary test. Their difference is the signed inner contribution at each outer pair. Multiply by the parity on the remaining prefix bits and the term's weight, then group and add by suffix assignment z. All suffix bits lie in the outer bags, so no information about z is lost. The resulting table is exactly G_a. Evaluating the bracket from the table is literal and exact.

The tiled cost is poly(input)·2^(n−δt), including the pair tables, the 2^(n−t) processed outer pairs, and the direct final correlations. This reduction does not enumerate the Cartesian product of the three bags.

## Crossover and extensions

Use duplication for k≤(δ/3)n/4. Its exponent is at most n−δn/4+O(1). Use tiling otherwise, where t≥δn/12−O(1), giving exponent n−Ω(δ²n). These exponents are uniform for integer k. Under Λ² log n=o(n), even the smallest long-mode tile has log N=t=Ω(n/Λ), which dominates Λ log log N as required by the active joint counting bound. Short mode always has log N=Ω(n). Outside the stated asymptotic regime, literal evaluation remains possible but no saving is claimed.

For gates whose polynomial is a fixed-size sum of products of three affine forms, the same constant-q conclusion holds with the [bounded separation-rank count](RANK-SLICED-REAL-TRIANGLE-COUNTS.md). At a fixed inner assignment, terms depending on just one outer bag go into its inner–outer table, and terms independent of the inner bag can go into the outer-pair threshold. The completely mixed part of one product has at most six products of one pure factor from each bag. This bounds the separation rank uniformly through every variable split and the duplication and bit flips above. Arbitrary dense cubic tensors are not included.

Another application is discovering the common XOR periods of polynomially many quadratic labels: assign to their Boolean outputs distinct powers-of-two weights. The resulting score is injective on the entire output vector, has polynomial-bit weights and uses q=1. Any efficiently evaluable Boolean top can then be counted by quotient representatives if this common period space is large. Symmetries of that top may be strictly larger than the common symmetry space; the algorithm does not claim to find those extra periods.

## Verification limits

Two literal BigInt replays check the decomposition, signed subtotals and exact energies against direct Walsh calculation. The first recovers 65 complete spans, including 33 Boolean label fixtures, and checks 3,288 prefix energies and 3,456 literal period decisions. The second independently checks 600 energies, including 83,328 replicated assignments and 18,624 tiled outer pairs, with mixed strict and weak gates. Both use literal exact counts for the fast backend. The written running-time reduction and dense quadratic algorithm are not Lean-formalized; the previous local parity lemmas apply to the same energy identity. No unrestricted threshold SAT, P vs NP, or priority claim.
