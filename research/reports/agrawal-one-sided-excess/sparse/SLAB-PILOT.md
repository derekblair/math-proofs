# Shared sample-size slabs

For a sample-size slab L≤n≤R<2L and intensity q=np in a certified
cell [lo,hi] of [1/64,R/2], replace L by max(L,ceil(2lo))
after reflection. For k<L use the self-mode cap at L and the
upper/lower deviance caps at the largest/smallest sample sizes.
Use the factorization e^(-aD)(1-e^(-(1-a)D)) for signed excess.
A count inside the intensity cell can contribute to either sign,
so bound it separately in the two signs with deviance lower bound
zero and the appropriate farther endpoint. Outside the cell, each
sign is fixed and the nearest endpoint supplies the deviance lower
bound. The large-count tail uses failures j=n-k≤R-L instead of
charging each possible endpoint k=n independently. The fixed-j
deviance is monotone in observed successes above q, so use the
lower cut k=L, n=L+j, and mode cap 1 (j=0) or 3/(5 sqrt(j)).
Every numerical check uses directed integer powers and roots.
All quantities compared are rational.

```sh
lake env bash /path/to/sparse/verify-slab.sh lean -j1 --stdin
python3 slab-adaptive.py 33 41 51 64 80 101 127 159 199 251
python3 slab-crossing.py 251 281 313 351
```

The 366,393-byte Lean input SHA-256 is `1067e3849830c1dfcb9a67c74e0d320a57e22206784b6cf4972e269941091a80`. Exit zero;
`countKL_fixed_failure_mono`, `signed_fit_top_by_failures`, and
`signed_fit_top_sum_by_failures` depend only on propext,
Classical.choice and Quot.sound.

The fixed-sign exact external run completed the adjacent slabs
33–40, 41–50, 51–63, 64–79, 80–100, 101–126, 127–158, 159–198 and 199–250
(9,430 cells, 18,860 signed comparisons). The crossing-aware run
completed 251–350 (1,506 cells, 3,012 signed comparisons).
Both use the same 17 tilt nodes and the anchor. Combined with
the earlier external all-tilt pilot and tiny-intensity bound,
the written assembly now covers n=1 through 350. The numerical
tables and unrestricted IV.2 are not kernel-verified.
