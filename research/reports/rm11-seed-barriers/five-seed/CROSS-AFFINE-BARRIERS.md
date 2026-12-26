# Cross-orbit Walsh-peak barriers for published 242 seeds

We use the five nine-bit truth tables printed in
[Kavut–Yücel, arXiv:0808.0684, §§3.1 and 4](https://arxiv.org/pdf/0808.0684).
The zero-based seed indices in the replay follow the paper's order. Their
absolute autocorrelation indicators are 40, 32, 56, 48, and 64; this invariant
makes the five seeds inequivalent under extended-affine changes. All their
Walsh maxima are 28. The peak counts are 210, 210, 210, 244, and 267.

For any **two distinct seeds** in this list, every pair of independently
affine-recoded peak supports has a common frequency. Thus an 11-bit
truth table containing any two such nine-bit restrictions cannot beat
nonlinearity 996, no matter how the other two restrictions are chosen.
This extends the same-seed result in the parent report to cross-orbit
constructions. The two-slice inequality is the same: at a common peak,
the inverse two-bit Hadamard rows selected for the pair have signed
sum with absolute coefficients (1/2,1/2,0,0). The maximum of the
four full Walsh coefficients is therefore at least 56.

## Exact affine search, including lifts

For source peak set (P_i) and target peak set (P_j), the problem is
whether an invertible affine map sends (P_i) into (Q_j=P_j^c).
Either direction can be tested since the affine map is invertible.
One fixed 5-flat contains respectively 30, 26, 28, 30, or 32 source
peaks; its image must be a 5-flat containing at least as many points
of (Q_j). The reduced-basis census, quotient map enumeration, and
internal normal constraints are described in the parent
`FULL-AFFINE-BARRIER.md`; here the source and target data may differ.

The normal constraints alone leave survivors in the 40-to-56 and
56-to-56 tests. We check the **full affine lifts** in those cases:

1. Let (B) be the quotient map and (A) the normal map. Their
   bases determine their full tables. The corresponding linear map
   (L) on the internal five coordinates is defined uniquely by
   (langle Aa,Lyangle=langle a,yangle) on a normal basis.
2. The set (T_q) of allowed translations in each paired coset
   is exactly the set of (tinmathbb F_2^5) for which
   (L(P_i[q])+tsubseteq Q_j[Bq]). This tests the whole set of
   32 positions, not just the occupancy of affine halves.
3. Enumerate (cin T_0). Each actual full affine lift uses
   a linear shear (S) from the four-dimensional quotient into
   the five-dimensional internal space, with (S(q)in T_q+c).
   Extend the image basis, testing every forced xor as it is
   assigned. The images for this shear need **not** be independent.
   This enumerates all affine lifts and is an exact test of
   containment for the selected (F'), (B), and (A).

The included standard-order replay disables triple propagation and
verifies the two cases with surviving normal maps. It gets 288 and
20,832 complete ((F',B,A)) checks and no affine containment in either
case, just as the default replay does. Controls use the source
itself, the full space, and a block-affine image with nonzero
coset-dependent shear. Autocorrelation and the 512 Walsh coefficients
are computed directly from each input table.

This excludes grafting these specific published witnesses, not all
nine-variable functions of nonlinearity 242. It neither improves the
unrestricted covering-radius bounds nor provides a Lean proof or
external review.

The replay verifies all ten distinct-seed pairs plus the same-seed cases
40, 56, 48, and 64. The 32-with-32 run is tracked separately; it is not
part of this claim. In the table below, the notation is by indicator,
not by truth-table weight.

| Source–target indicators | 5-flats surviving total occupancy | Quotient pairs with nonempty normal domains | Full lift checks |
|---|---:|---:|---:|
| 40–40 | 678 | 29,988 | 0 |
| 40–32 | 251 | 7,488 | 0 |
| 40–56 | 1,327 | 33,504 | 288 |
| 48–40 | 654 | 0 | 0 |
| 64–40 | 9 | 0 | 0 |
| 56–32 | 12,716 | 41,376 | 0 |
| 48–32 | 183 | 0 | 0 |
| 64–32 | 3 | 0 | 0 |
| 56–56 | 28,004 | 425,844 | 20,832 |
| 48–56 | 1,207 | 0 | 0 |
| 64–56 | 12 | 0 | 0 |
| 48–48 | 6 | 0 | 0 |
| 64–48 | 0 | 0 | 0 |
| 64–64 | Disjointness impossible by cardinality | | |

Run `bash verify-five-seeds.sh` with a C++20 compiler. In every case
the checker exits nonzero if it finds a containment.
