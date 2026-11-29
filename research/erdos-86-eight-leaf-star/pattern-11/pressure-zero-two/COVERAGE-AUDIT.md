# What the pattern-11 closure does and does not settle

Published boundary checked at #143 head c63113c249cc64017c247bbade19cb0d140a47b5. It includes:

- [1,370 witness](https://github.com/derekblair/math-proofs/blob/c63113c249cc64017c247bbade19cb0d140a47b5/research/erdos-86-eight-leaf-star/witness-1370/README.md).
- [27-hole 12/15 exclusion](https://github.com/derekblair/math-proofs/blob/c63113c249cc64017c247bbade19cb0d140a47b5/research/erdos-86-eight-leaf-star/endpoint-1371/holes-12-15/README.md): 15 positive-hint LRAT checks.
- [Pattern 13 modulo-four appendix](https://github.com/derekblair/math-proofs/blob/c63113c249cc64017c247bbade19cb0d140a47b5/research/erdos-86-eight-leaf-star/endpoint-1371/mod-four-pattern-13/README.md) (four traces for interior triple counts 2–4) and [completion](https://github.com/derekblair/math-proofs/blob/c63113c249cc64017c247bbade19cb0d140a47b5/research/erdos-86-eight-leaf-star/endpoint-1371/pattern-13-completion/README.md) (12 traces for counts 0–1).
- [Pattern 11 preliminary and tail](https://github.com/derekblair/math-proofs/blob/c63113c249cc64017c247bbade19cb0d140a47b5/research/erdos-86-eight-leaf-star/pattern-11/README.md): 11 of the 13 near-origin cases; then 28 pressure-eight and 26 pressure-six traces in the two remaining cases 0/1, plus two overlapping contact exclusions.

The new local bundles exclude pressure four (36 corrected fresh traces), pressure two (37), and pressure zero (66). There are also three optional independent modulo-three-only pressure-zero traces for the four-disjoint-pair partition. The anchored component is defined by the fixed weight-two holes, connected in cases 0 and 1; its pressure is even and at most eight. Case 1 has an anchored pair and thus cannot have pressure zero. The five levels exhaust both tails, so the ordered main chain of 11+28+26+36+37+66=204 checked traces closes pattern 11. The two contact proofs and three ternary alternatives are redundant to this count.

## Other branches are not closed by this chain

Let k be the number of holes in a minimizing-hole maximizing signing; the standard switch/fill argument permits independent holes. Put k_i for each parity shore, E=347−k for the signed retained-edge sum at the exact 1,371 endpoint. E is even so k is odd. The field t is zero at holes, and its parity at a retained site equals the number of adjacent holes modulo two. The square norm on shore i is 8(128−k_(1−i)). Thus

    S_i = 8(128−k_(1−i)) − 5E + 6(128−k_i)
        = 57−3k+2k_i >= 0,

by the integer inequality (t−2)(t−3)>=0 on retained sites. Summing gives k<=27. Also (t−2)(t−4) is nonnegative for even t and at least -1 for odd t. The number of odd-field sites on shore i is at most 8 k_(1−i), leading to 6E <= 2048−8k_i for each shore. The larger shore has at least (k+1)/2 holes, so k>=19. These inequalities allow exactly the following unordered splits:

| Total | Splits not ruled out by the arithmetic |
| --- | --- |
| 19 | 9/10 |
| 21 | 10/11 |
| 23 | 10/13, 11/12 |
| 25 | 11/14, 12/13 |
| 27 | 12/15, 13/14 |

The first six splits are not excluded by any pattern-11, pattern-13 or 12/15 certificate. The public profiles.py in the 12/15 appendix also finds remaining locally admissible coupled field profiles at each of them. In the 27-hole 13/14 split, a field-1 exceptional vertex is separate from the fourteen zero-based field-4 anchor patterns. Only IDs 11 and 13 are fully covered by this source chain. IDs 4,6,7,8,12 had separate historically accepted local checks, but were not part of the published chain at the pinned boundary and their artifacts were lost on workspace reset. IDs 0,1,2,3,5,9,10 and the field-1 alternative remain unresolved by the stated evidence even if those five local checks are recovered. In particular this chain cannot lower the 1,371 upper bound, and it cannot make a claim about unrestricted Erdős #86. The prescribed-star interval is still 1,370–1,371.
