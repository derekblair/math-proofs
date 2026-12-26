# A rate-specific lower-side Poisson pilot

The current common lower analytical cutoff is intensity q ≥ 900. A squared threshold S² that depends on the residual rate a leaves only 1,670 of 3,961 residual lower-side comparisons on the existing adaptive grid after its first 32 boxes. That is 57.8% fewer comparisons than using the common cutoff. A crossing cell is included whenever its left endpoint is strictly below S². This is a count of proof obligations, not a measured execution-time speedup.

For q ≥ S² and 1/(2S²) ≤ 8a/15, the proof budget is
```
(3/4)(1/sqrt(a)-1) + G(a)/S + (1+5S/6) exp(-(8/15)a S²),
G(a) = (1-a) min(1/(1+a+a²/2), 10/(27a)).
```
The tail factor follows from the tangent to sqrt at S² and exp(t) ≥ 1+t. The head uses the existing signed Gaussian integral and the maximum-excess estimate. In the unchanged order of the 17 rates, the candidates for S are 30, 28, 24, 19, 17, 15, 13, 11, 9, 9, 8, 7, 7, 6, 6, 7, 12.

- [PoissonPerRateArithmetic.lean](PoissonPerRateArithmetic.lean) verifies all 17 exact rational inequalities, including the tail-growth premise. It uses a rational lower bound for sqrt(a) and a degree-20 positive Taylor sum for the exponential. Exact 2,411 bytes, SHA-256 `40ccdfe25c5a0541fb60916fb48d04d95abd619d77e828f3aba7fa1adb8b9925`.
- [PoissonPerRateEnvelope.lean](PoissonPerRateEnvelope.lean) verifies the arbitrary-threshold tail envelope and weight bound. Exact 2,457 bytes, SHA-256 `2ad09ca1383d5be4b3ff517caf83d5718832be356c2e1199a2e29009896efa6c`.

Both replays separately exit 0 with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`; use `lake env lean -j1 --stdin < FILE`. All three named results use only standard axioms. A combined real Poisson cutoff theorem at the 17 thresholds has not yet been checked, so they do not yet replace the replay obligations in Lean. The full binomial conjecture is not marked solved.
