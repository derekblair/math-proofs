# Minimum cuts eight and nine both require short rank six

In the 31-point, affine-rank-eight, weight-136, half-distance-158
reduction of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the last three short-rank-seven cases are excluded, all at minimum cut nine.
These had exactly 12 corrections. Charts 3 and 4 yield no locally
admissible phase; chart 1 yields 13,253 residue-orbit entries, all
excluded by the opposite-side mean screen. Two additional short-rank-six
cases at cut eight are also excluded.

All five new scopes have an eight-residue partition with zero survivors,
totalling 74,333,646,974 nominal ordered support pairs and 14,853
physical mean calls. The cumulative census closes 44 of 60 atlas
scopes. The only 16 left require both short rank six and 12 corrections.
The manifest and eight-residue terminal records accompany this report.

An independent check counts size-12 subsets of nonzero centered sites
subject only to the required total XOR and the palette at frequency
zero. It labels each subset by the XOR of its first six sorted sites
modulo eight. All 23 saturated scopes agree in total with a second
method, Fourier coefficient extraction: for each character multiply
the elementary symmetric coefficients of its values on the positive
and negative centered sites, using just the allowed negative counts,
and sum with the target character sign. Both also agree with direct
enumeration in 120 small controls. These relaxed counts do not exclude
any additional scopes, and are not the solver's nominal pair counts,
which include orbit pruning and allow different half-peak completions.

The exclusions here are exact external computations. They are neither
end-to-end Lean certificates nor a solution to Open Problem 1.
