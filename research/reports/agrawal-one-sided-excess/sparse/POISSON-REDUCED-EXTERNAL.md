# Reduced signed Poisson numerical cover

A second exact run of the same split-cache C++/GMP checker uses Q=16816, K=32768, and 9/10 of the original tangent allowances. It checks 1,071 adjoining intensity boxes, 2,141 attempted boxes, and 36,414 accepted signed inequalities. The minimum integer margin is 1342368963372 at scale 2^56. The original 1,847-box proof route remains available.

Generate the rates with `python3 poisson-reduced-rates.py`. Their SHA-256 is `0612e139dc975d41f8e5dd5478576f53d1e3ec2ca8feb9fd645368e3e107ae4b`. Compile `poisson-split-cache-cover.cpp` with C++17 and GMP, then run `./cover 16816 32768 < poisson-reduced-rates.tsv > cover.tsv`. Omit the last summary line to obtain `poisson-reduced-cover.tsv`; the endpoint SHA-256 is `3ec6ac6993d06ac5f9c7c3da840b16fad0f6f2f5a639e00afc9420a6115650b0`.

The narrower regime is intended for n ≥ 655360 and variance at most 16384, after reflection to p ≤ 1/2. Iterating q(1−p) ≤ 16384 with p=q/n gives q ≤ 16816. The reduced cut requires a new transfer proof plus a bound for the omitted tail; neither that proof nor the new box checks should yet be counted as Lean verified. This file establishes the exact reduced numerical computation only.
