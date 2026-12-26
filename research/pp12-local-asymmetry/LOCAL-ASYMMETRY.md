# A consequence for unsigned order-12 elation semibiplanes

This note joins conditional local results; it does not assume local
symmetries extend to the whole semibiplane.

1. The [prior derived one-factorization bound](https://github.com/derekblair/math-proofs/blob/31dd54f6d4378d188d9b9c0bef2216a902d8782f/research/pp12-local-rank-two-type-zero/README.md)
   says every local automorphism group is trivial or C2. The
   [prior fixed-vertex checks](https://github.com/derekblair/math-proofs/blob/31dd54f6d4378d188d9b9c0bef2216a902d8782f/research/pp12-local-involution-four-fixed-complete/PROOF.md)
   establish that a nonidentity element fixes no local vertex.
2. The involution acts on an odd number of colors (eleven), so it fixes
   exactly one of 1, 3, 5, 7, 9, 11 colors.
3. The prior [eleven-fixed](https://github.com/derekblair/math-proofs/blob/31dd54f6d4378d188d9b9c0bef2216a902d8782f/research/pp12-k6-fixed-color-complete/REPOSITORY.md)
   and [nine-fixed](https://github.com/derekblair/math-proofs/blob/31dd54f6d4378d188d9b9c0bef2216a902d8782f/research/pp12-k6-nine-fixed-full-exclusion/README.md)
   packets, the [seven-fixed](https://github.com/derekblair/math-proofs/blob/3793e1b61c1b7e3249f57e2b9e2efb330e7290a8/research/pp12-k6-seven-fixed-complete-exclusion/README.md)
   and [five-fixed](https://github.com/derekblair/math-proofs/blob/731f06e2f322cb263fcc60824db78b5e564f4e93/research/pp12-k6-five-fixed-complete-exclusion/README.md)
   packets, and this packet's three-fixed and [one-fixed](ONE-FIXED.md)
   arguments dispose of that list.

Thus the derived K12 one-factorization at each root of an unsigned
order-12 elation semibiplane has **trivial vertex automorphism group**.
This does not assert trivial automorphism group of the semibiplane itself.

## The quotient has no type-preserving subgroup of order four

The [full local model note](MODEL.md) proves that the transpose is again
an unsigned elation semibiplane. It also spells out faithfulness of both
row and column stabilizers. Both stabilizers are therefore trivial, and
the type-preserving quotient group Γ acts freely on each of the 72-element
point and block sets. Orbit–stabilizer gives |Γ| dividing 72.

This unsigned incidence structure is exactly a symmetric transversal
design STD₂[12;6]: it has twelve classes of six points and twelve classes
of six blocks, with permutation incidence between classes and exactly
two common incidences for any cross-class pair on either side. See the
[definition in Akiyama and Suetake, section 2](https://ajc.maths.uq.edu.au/pdf/43/ajc_v43_p133.pdf#page=2).
The [order-four semiregular obstruction for STD₂[12;6]](https://doi.org/10.1002/jcd.20175)
now applies. If four divided |Γ|, a Sylow 2-subgroup would contain a
subgroup of order four, acting freely on both sides, which that theorem
excludes. Thus |Γ| divides 18. In the liftable case the prior signing
result makes Γ a 2-group, so **|Γ| is 1 or 2**.

None of this excludes asymmetric order-12 projective planes or even
all liftable unsigned elation quotients. It is not an end-to-end Lean
verification of the combined local classification.
