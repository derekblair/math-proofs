# A self-contained proof of the binary Cayley case

**Written proof, not yet Lean-verified or independently reviewed.** Every triangle-free Cayley graph on F₂^r has a half with at most N²/50 edges. This version removes the dependency on the Davydov–Tombak and Bruen–Wehlau cap structure theorems. For the stronger numerical coefficient (3−√3)/64, see the [previous proof](ALL-BINARY-CAYLEY.md), which still uses the published cap theorems above degree N/4. Neither version proves general Erdős #128.

Use the same notation: α is the generator density, −μ is the least nontrivial normalized Fourier coefficient, and the optimal half fraction is (α−μ)/8. For a nonempty sum-free set, μ>0. The translate-disjointness argument gives α≤1/2. The cubic moment gives μ≥α²/(1−α). If α≤1/4 the [local pair inequality](ALL-BINARY-CAYLEY.md) and its small-density verification already suffice, without cap structure.

For α≥1/4 we have α≤3μ. Each of the remaining paired coefficients x,y lies in [−μ,α], since f≥0. For such pairs the pointwise inequality strengthens to
```
xy(x+y+μ) ≤ 7/8 · [x²(x+μ)+y²(y+μ)].
```
For mixed signs, the left side is nonpositive. For negative x,y the earlier proof already bounds the left side by half the charge on the right. For nonnegative x,y, writing R for the unscaled right side, we have
```
R − xy(x+y+μ) ≥ μ(x²+y²)/2,
R ≤ 4μ(x²+y²).
```
The first inequality follows from the same polynomial difference from the earlier proof, and the second uses x,y≤3μ. Thus R−left≥R/8.

Sum the paired inequalities at the minimum frequency. The left sum equals μ(α²−μ/2), and the unscaled right sum equals μ α(1−α)−α³, as in the earlier proof. After rearrangement:
```
4 μ² + μ α(7−15α) − 7α³ ≥ 0.
```
If a half of size N/2 could not meet the conjectured bound, then μ<α−4/25. In fact even μ≤α−4/25 leads to a contradiction. The left side is nondecreasing for μ≥α/3: for u≥v≥α/3 its difference is (u−v)[4(u+v)+α(7−15α)], and the bracket is positive since α≤1/2. Hence the preceding expression is at most its value at α−4/25, namely
```
P(α) = −22α³+(67/5)α²−(12/5)α+64/625.
```
The exact certificate
```
P(α) = −1441/831875 − (α−3/11)²(22α−7/5)
```
proves negativity for every α≥1/4. This completes the all-density binary Cayley proof.

The [candidate Lean scalar file](PairedFourierScalarCandidate.lean) records the real inequalities and rational certificates separately. It is uncompiled and does not formalize finite Fourier identities, the minimum-half character argument, or the full theorem. A [finite replay](check-density-free-pairing.mjs) checks the new pointwise charge in exact integer arithmetic. No independent review, priority claim or solved-in-Lean claim.
