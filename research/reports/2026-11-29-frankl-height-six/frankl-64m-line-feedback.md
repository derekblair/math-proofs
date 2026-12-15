# Rank-two line bound throughout the linear-size ground regime

For a normalized minimum empty-set-free strict-majority counterexample of height at most six with n≥64,000,000, every rank-two line has size at most 4.7√n+20,000≤.0009n. This is the same feedback method as the [1.7 billion reduction](frankl-height-six-finite-billion.md), with constants arranged for the entire known linear-size regime.

Suppose k>4.7√n+20,000 and put r=4.7√n≥37,600. The exterior block frequency bound is s=n−22n/k, which exceeds n−k; all exterior H-plus-point closures then have rank three. The induced intersection-closed quotient on b blocks is unchanged. Its h containers satisfy the q-block inclusion-exclusion bound h≤qt/(q−1)+qb/2 for q≤b, the singleton upper-fiber bound b²≥2s, and b s(s−1)(s−b)≤h³. There are at least 100 blocks by the singleton bound.

Here k>57,600, so s>.9996n and s(s−1)>.999n². Also 22n<r², so s−b≥k−22n/k>40,000−20,000²/(r+20,000)>33,000. Using q=7, t≤20n and b≤n gives h<27n. The successive pair-count substitutions yield b<.6n from 27³/[.999·33,000]<.6, and then b<50,000 from 27³/[.999·.3996]<50,000. Using q=100 now grants h<20.25n and s−b>.9988n. A final application gives b<8,400 from 20.25³/[.999·.9988]<8,400, contrary to b²≥2s already at 64 million.

[Lean](frankl-64m-line-feedback-audit.lean) verifies the complete symbolic feedback deduction from these explicit incidence/size inequalities. The underlying normalized structure and line/block projection are justified in the preceding draft. This supporting theorem is used in the [new finite reduction](frankl-plane-cap-64m.md), not an independent proof of the conjecture.
