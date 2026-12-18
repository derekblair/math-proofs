# Distinct absolute spectra in the signed chart bank

Each of the 109 rank-seven local template spectra has a different
absolute Walsh histogram, including the zero coefficient count. This
rules out consolidating two charts by a permutation of the 128
coordinates, even if arbitrary coefficient sign changes are allowed.
That includes a spectral affine reindexing followed by modulation or a
global sign. It does not exclude other reductions between physical
domains and does not eliminate a correction scope.

An exact independent Python audit checks the histograms against the
representatives in the first replay bundle. Lean 4.34.1 checks that
the resulting histogram list has length 109 and contains no duplicate,
using ordinary kernel `decide`, no axioms and no `native_decide`.
The Lean proof is about the listed data; its correspondence to the
external files is the separate Python step.

```sh
python3 audit-min11-absolute-profiles.py
lean --trust=0 -DwarningAsError=true Min11AbsoluteProfiles.lean
```
