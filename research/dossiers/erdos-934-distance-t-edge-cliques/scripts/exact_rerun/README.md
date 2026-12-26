# Exact-rational re-certification of the uniform constant 10^-(0.31 t + 7), 3 <= t <= 200

Status: AI-assisted, not peer reviewed. Partial progress on the clique version omega(L(G)^t) only.

What this is. `run_exact.py` re-runs the budget of paper Theorem `thm:lat` (notes/LATERAL_2T.md, scripts/lat2t/, verify/v_lat_budget.py) in exact interval arithmetic:
the epsilon = 10^-(0.31 t + B) is enclosed in a rational interval of relative width < 1e-100, every operation is outward-rounded `fractions.Fraction`
arithmetic, and every side condition and the final "total < 0" are decided with disjoint enclosures (otherwise the t is reported AMBIGUOUS).
Parameters are the robust ones: K3 = 132, K5 = 3000 (DS(5) tripled), strict per-root caps. The optimiser inside `verify/v_lat_budget.py` (mpmath) only proposes the parameter point; the check itself is exact.

Results (committed logs, one line per t):
- `exact_B7.log`:  eps = 10^-(0.31 t + 7)   -> 198 of 198 OK (t = 3..200), 0 FAIL, 0 AMBIGUOUS. Normalised total 2^t * total is -0.134 at t = 3 and -0.982 at t = 200.
- `exact_B7p5.log`: eps = 10^-(0.31 t + 7.5) -> 198 of 198 OK (t = 3..200).
So the uniform constant 10^-(0.31 t + 7) is what is certified. The per-t values quoted in the paper (c_3 = 1e-8, ...) are sample values from the earlier floating-point table.

Usage: `python3 run_exact.py <2B> <t0> <t1>` with 2B = 14 (B = 7) or 15 (B = 7.5). Needs `mpmath`.

Provenance and file integrity. The files are byte-identical to the originals produced on the box on 10 Dec 2026 (the sha prefixes quoted on the project board, 3877e002 ivq.py, 45434daa vl_q.py, c36da922 vb_q.py, 7df26bdc run_exact.py, 1a21b7ba exact_B7.log, 3a442c9a exact_B7p5.log, are prefixes of the plain
**SHA-256** of each file (`sha256sum`), not of the git blob hash). Full SHA-256 values: see `SHA256SUMS` in this folder.

Caveats (unchanged from the box):
- `run_exact.py`, `vl_q.py` still contain the original absolute `sys.path.insert` lines (`/var/tmp/ver934-9`, `/workspace/research/E934EXACT`). To re-run, copy this folder next to `../../verify/v_lat_budget.py` and edit those paths (editing would change the file hashes above, so it was not done in this commit).
- The exact check certifies the arithmetic of the budget given the paper's lemmas; it does not certify the lemmas themselves (see ../../SIDE_CONDITIONS.md).
