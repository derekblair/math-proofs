# The remaining mixed-rank eleven-site cell must have Fourier weight 20

In the 31-point minimum-ten branch, the rank-six short case now requires spatial ranks (6,6,5), with two ten-site cells and one eleven-site cell. The [all-full-rank proof](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SIX-ALL-FULL.md) excludes (6,6,6) and explains why the other ten-site cell cannot have rank five. This note also excludes Fourier weights 26 and 32 in the rank-five eleven-site cell.

## Its annihilator forces zeros in both ten-site unsigned spectra

At the nonzero normal annihilating the rank-five eleven-site cell, that cell has unsigned Walsh magnitude 11. The [unsigned capacity](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-HIGHER-RANK-BUDGET.md) on all three cells therefore forces both ten-site unsigned coefficients to vanish. But the unique size-ten rank-six, weight-28 signed spatial template (support mask `0000000300038117`) has no zero unsigned coefficient at any nonzero direction: there are 54 magnitudes two and nine magnitudes six. The unsigned magnitude spectrum is invariant under the spatial affine and sign-character equivalence. Thus both ten-site signed Fourier weights are at least 31.

The eleven-site signed support weights in rank five, lifted back to six coordinates, start at 20, 26, 32. The sum of the three support sizes cannot exceed 88. It follows that weight 32 is impossible and weight 26 forces ten-site weights 31 and 31. Of the two weight-31 spatial templates, only the one with support mask `0000000300034117` has nonconstant unsigned zeros. Its spectrum has 24 such zeros, plus 22 magnitudes two, 8 magnitudes four, and 9 magnitudes six.

## Exact weight-26 exclusion

The [rank-five eleven-site catalogue](rank5-eleven-low.cpp) and [ordered-basis replay](rank5-eleven-low-orbits.cpp) give exactly two signed spatial templates at Fourier weight 13 in five coordinates, hence weight 26 after lifting. Fix the unique compatible weight-31 ten-site template, and place each eleven-site template in turn, using the [same symmetry-reduced linear-map and frequency-shift search](rank6-mixed-weight26.cpp) as for the all-rank-six case. At total weight 88 the second ten-site support is forced to be the complement of the symmetric difference, with first/eleven intersection size twelve. The necessary signed translate-overlap histogram of that second ten-site support never occurs.

| Eleven-site template | Linear maps modulo template symmetries | Shift choices meeting the intersection requirement | Matching translate histograms |
|---|---:|---:|---:|
| 1 | 3,725,568 | 49,533,120 | 0 |
| 2 | 3,548,160 | 47,078,544 | 0 |

Use `EXTRA_CXXFLAGS=-march=native bash replay-mixed26.sh`. The [template catalogue](rank5-eleven-low-orbits.log) and [first](rank6-mixed26-1.log) and [second](rank6-mixed26-2.log) outputs are exact, and the replay checks a second basis-order implementation. ## Weight 20 at total support weight 88

Before this check, the remaining profiles, up to swapping the ten-site cells, are (31,31,20), (31,34,20), (31,37,20), (34,34,20). The last two again have total 88 and a forced third support. The [expanded ten-site catalogue](rank6-expanded-ten-orbits.log) has one unsigned-zero-compatible orbit at weight 31, three at weight 34 and six at weight 37. There is a unique rank-five eleven-site orbit at weight 10, so its lifted signed Fourier weight is 20. For (31,37,20), fix the sole compatible weight-31 spatial template; for (34,34,20), try each of the three compatible weight-34 templates in the fixed position. Use the same complete linear-map and frequency-shift search for the eleven-site cell and test the resulting translate-overlap histograms against every permitted second ten-site template.

| Fixed ten-site template | Map representatives | Shift choices | Matching histograms |
|---|---:|---:|---:|
| weight 31, template 1 | 79,872 | 508,320 | 0 |
| weight 34, template 1 | 88,320 | 929,424 | 0 |
| weight 34, template 2 | 92,160 | 999,872 | 0 |
| weight 34, template 3 | 85,760 | 865,728 | 0 |

The [tight weight-20 replay](replay-mixed20-tight.sh) recompiles both complete signed orbit catalogues and reproduces every exact output.

Only profiles (31,31,20) and (31,34,20) remain in this mixed-rank case. Neither the rank-seven branch nor the original conjecture is settled. The geometry is written and the searches are exact external replay, not end-to-end Lean.
