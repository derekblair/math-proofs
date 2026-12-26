# Effective finite-length consequence of the continuum three-switch gap

The four-survivor channel now chooses four distinct positions uniformly from n bits and reports their values in order. For every integer n≥2,000,000, its at-most-three-switch capacity is less than 1.20265 nats per use, while an explicit unrestricted finite prior achieves more than 1.20270 nats. This is a consequence for all n beyond a conservative threshold, not an earliest-onset claim, a theorem about iid deletions, or an exact unrestricted capacity.

Embed an n-bit input as a pure step signal on n equal intervals. For four independent uniform sample times, condition on their intervals being distinct; the resulting row is exactly the four-survivor discrete row. The union bound on coincidences is 6/n, so the continuum and finite rows differ in total variation by at most 6/n uniformly in the input. An at-most-three-switch word embeds in the certified continuum short-input class. For the exact dual Q of PROOF.md,
```
D(P_finite||Q) ≤ D(P_continuum||Q)+f(6/n)+(6/n) ln(Qmax/Qmin),
f(e)=e(1+ln 15−ln e).
```
This follows from the entropy bound in PROOF.md and the fact that the change in expectation of a real function is at most its range times total variation. The positive error bounds decrease with increasing n; exact replay at n=2,000,000 bounds this expression by 1.20265.

For the finite lower bound use the same five-orbit weights as PROOF.md. Keep the constants; round each interior breakpoint of the two- and three-run input templates to its nearest index multiple of 1/n; and use the length-n alternating word for the third input. The union bound for four sampled bits hitting a disagreement in the two- and three-run shapes is at most 4/n (two breakpoints each moving ≤1/(2n)). The no-interval-collision transfer adds 6/n to each, so their finite rows are within 10/n of the continuum rows. For the alternating embedding, group intervals in adjacent pairs and discard the possible final singleton. In four iid samples, the probability of hitting the singleton is ≤4/n, and the probability of repeating some pair is ≤6 Σ_pairs(2/n)²≤12/n. With neither issue, sorted bits are independent fair bits. Thus the alternating finite row is within (16+6)/n≤23/n of the uniform law on sixteen outputs.

The total weights of ordinary nonconstant/alternating rows are respectively s=454488/10^6 and a=10550/10^6. Comparing with the continuum calculation using the uniform third row, the information loss is bounded by
```
f((10s+23a)/n)+s f(10/n)+a f(23/n).
```
This also decreases in n; the exact check at n=2,000,000 leaves mutual information >1.20270. Therefore no prior supported only on at most three switches attains unrestricted capacity at any of these lengths. This asymptotic fixed-output result does not transfer directly to ordinary iid deletion capacity, where the number of survivors is unbounded on long inputs and block boundaries are not observed.

Replay with `cat check.js finite-transfer.js | node`. The first stage runs the exact continuum cube proof, and the appended check verifies the new arithmetic, using the same outward operations.
