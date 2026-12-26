# Joint difference-cut parity for a proposed Walsh-magnitude lift

This note gives an exact necessary screen for the remaining magnitude lifts in the balanced-nine search. It does not assume a convenient sign pattern and is not an exclusion of a chart or a solution of the open problem.

Let $G=\mathbb F_2^m$, $N=|G|$, $C:G\to\mathbb Z$, and $M=|C|$. Given candidate Walsh magnitudes $W$, first compute $B(t)=H(W^2)(t)/N$, with $H$ the unnormalized Walsh transform. If $W=|H(C)|$, expansion over $x,y$ and character orthogonality give $B(t)=\sum_x C(x)C(x+t)$. In particular $B(0)=\sum_x M(x)^2$.

For $t\ne0$, partition $G$ into unordered pairs $\{x,x+t\}$, putting weight $w=M(x)M(x+t)$ on each pair. Let $b(x)$ be one for a negative sign and zero for a positive sign. If $U(t)=2\sum_{\{x,x+t\}} w$, then
$$
U(t)-B(t)=4\sum_{\{x,x+t\}} w[b(x)\ne b(x+t)] .
$$
The doubled-list identity is verified in [Lean](WeightedDifferenceCut.lean). It implies the individual checks $B(t)\in\mathbb Z$, $|B(t)|\le U(t)$, and $B(t)\equiv U(t)\pmod4$. More strongly, reducing the cut on the right modulo two gives one linear equation in the *same* spatial sign bits for each difference. Its coefficient at $x$ is $M(x)M(x+t)\pmod2$. Solve jointly, not separately for each $t$. A linear combination with even column sums and odd right side proves that no sign assignment exists. Passing the gate is not sufficient.

The [seven-variable control](joint-fixture.txt) has 40 nonzero spatial entries. Switch magnitudes 0 and 16 at frequencies 113 and 91 in its true spectrum. This preserves the total squared magnitude and every entry of $|H(C)/4|\bmod4$, and all 127 individual difference checks still pass. The joint parity system rejects it. This makes the screen strictly stronger than checking those scalar tests together with magnitude residues through mod four. The [Lean certificate](WeightedCutFixture.lean) verifies the contradiction for the 19 listed directions. The spectrum and right-side reconstruction currently use [external exact Python](emit_joint_certificate.py), not an end-to-end Lean Walsh formalization.

Verification: Lean 4.34.1 accepts the weighted identity and fixed parity contradiction without custom axioms, `sorry`, or `native_decide`. The [external controls](autocorrelation_gate.py) retain 8,561 valid spectra. On 2,000 controlled energy-preserving magnitude swaps, the gate rejects 1,626 for a fractional autocorrelation, 144 for an individual bound or congruence, and 15 additional cases only when signs are tied across differences. The 215 passes are not asserted to be feasible. No benchmark against a best-known algorithm, general novelty, or target-chart speedup is claimed.
