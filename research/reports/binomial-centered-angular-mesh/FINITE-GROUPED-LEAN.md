# Grouped finite sparse-middle branch of Agrawal IV.1

The remaining sample-size interval is (1\le n<5600), with (0<p\le1/2),
(np(1-p)\le400), and (a=1-x\in[1/6,7/8]). The analytic reduction to a finite
certificate now replays in Lean 4.34.1, with the mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The terminal conditional
theorem is `agrawal_IV1_sparse_finite_of_slabs` in
[`FiniteSlabFamily.lean`](FiniteSlabFamily.lean).

The mode envelope for a slab `L..N` is bounded above over a count block
by the larger mode envelope at its two endpoints. At a fixed size `L`,
moving the count toward the center reduces its self-mode likelihood.
The ratio identity is a comparison of `(1+1/k)^k` with its reflected
counterpart, including the endpoint cases. For the deviance lower bound,
binomial count KL splits into two Poisson deviances, monotone toward the
intensity from the same side. The point in the count block nearest the
intensity interval therefore provides a common lower bound. These two
bounds let one count block contribute one directed numerator instead of
enumerating every count. The cached mode calculation and the secant
proof connect that numerator to the literal binomial KL moment.

Outside Lean the grouped certificate has 83 adjoining sample-size slabs
and 27,960 consecutive intensity intervals, obtained by binary splitting
(depth at most 14) of the lattice of step 1/1024. All 83,880
rate comparisons are strict, using exact integers and GMP. Reproduce:

    g++ -O3 -std=c++20 finite-grouped-cover.cpp -lgmpxx -lgmp -o /tmp/finite-grouped-cover
    python3 replay-finite-grouped.py /tmp/finite-grouped-cover > finite-cover.tsv

The exact TSV has SHA-256
`be1ca6c1c57ccc8b98bfad9eed9fd06e2c40c321040f1dfa3e745b57ad57a6b9`.
This log is not trusted by Lean. The terminal theorem still takes
the finite slab predicates as premises; a complete kernel replay of all
27,960 intervals and the full-conjecture assembly remain to be done.

Analytic replay:

    bash VerifyFiniteGrouped.sh lean -j1 --stdin

The input used for that replay had SHA-256
`ff839274920f80d474c9ef50312e77c9637dd180583cfdfec7a84f31a5070df`.
The terminal theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound`.
