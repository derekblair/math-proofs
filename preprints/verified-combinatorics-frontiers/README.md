# Verified Combinatorics Frontiers (PR #142)

This preprint documents the complete, unconditional Lean 4 formalization of all
three dossiers in pull request `#142` (`research/verified-combinatorics-frontiers/`):

1. **Five-cycle Ramsey upper bound** (`lean/MathProofs/FiveCycleRamsey/`, 14 modules):
   `e(G) <= 6 alpha(G)^2` (tight at `K_4`), `5 e(G) <= 27 alpha(G)^2 + 15 alpha(G)`,
   and `R_K(C_5) <= 5 sqrt((54/5)^(K-1) K!)`.
2. **Uniform progression lower bound for ordered r-full representations**
   (`lean/MathProofs/Erdos940/`, 9 modules):
   `T_r(X; a, M) >= c_r X / M` uniformly for `X >= C_r M^r`, for `r >= 4` with
   `gcd(a, M) = 1` and for `r >= 5` without any coprimality condition.
3. **Exact optimum of the 40-anchor C_19 wide strip repair**
   (`lean/MathProofs/C19StripRepair/`, 4 modules):
   exact local optimum `200` (total optimum `235`) for independent sets in
   `Circ(Z/21; +/-1,+/-2,+/-3) x_strong (Circ(Z/21; +/-1,+/-2,+/-3) x_strong C_19)`
   extending the 35 frozen vertices of the 235-word product seed.

## Files and PDF status

- `paper.tex` — pure-ASCII LaTeX manuscript claiming strictly what the 27 Lean
  modules prove (every `\lean{...}` identifier is checked against fresh
  Lean 4.35.0 `.olean` builds).
- `paper.pdf` — built on the coordinator desk (TinyTeX pdflatex, 7 pages,
  SHA-256 `62a8f66e33e22db6547e69555ec1a9b10d12f566612757f1c3b3b2808353e739`)
  from `paper.tex` SHA-256
  `072f39f27009b962fea207e8e0f8551330f6362f49796748d623764eff596306`
  (one-line `\lean` macro fix for math mode; claims unchanged). Rebuild with:
  ```bash
  pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
  ```
- Verification receipt: [`../../VERIFY-142.md`](../../VERIFY-142.md).
- Per-family Lean documentation:
  - [`../../lean/docs/five-cycle-ramsey.md`](../../lean/docs/five-cycle-ramsey.md)
  - [`../../lean/docs/erdos-940-ordered-progression.md`](../../lean/docs/erdos-940-ordered-progression.md)
  - [`../../lean/docs/c19-strip-repair.md`](../../lean/docs/c19-strip-repair.md)
