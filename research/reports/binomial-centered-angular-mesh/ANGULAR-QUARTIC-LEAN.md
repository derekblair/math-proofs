# Quartic angular kernel and a five-box Bernstein certificate

This replaces the 640-by-1,024 directed quadrature for the bound (L(u)≤ 29/50) in the large-tilt proof. The **quartic minorant and endpoint exponent are checked in Lean**. The five Bernstein comparisons are exact rational Python checks and have not yet been connected to the kernel in Lean.

Let (H(v)=1-v^2+2v^2log v), and put (t=1-v). For (0≤ v≤ 1),

    H(v) ≥ Q(t) = 2t² − (2/3)t³ − (1/3)t⁴ ≥ (2−t)t².

For (v>0), the first difference equals (v D(v)), where

    D(v) = (v³ − 6v² + 6v log v + 3v + 2)/3,
    D'(v)=v²−4v+2 log v+3, and D''(v)=2(v−1)²/v.

Since (D(1)=D'(1)=0), this gives (D(v)≥0); at (v=0) the minorant holds by direct evaluation. Lean also checks (0≤ Q(t)≤1) and the quartic endpoint exponent (-2 log(cos v)≥ v^2+v^4/6) on ([0,π/2)). The latter follows by integrating derivative bounds in sequence: first for tan(v), then for tan(v) − v, and finally for −2 log(cos v).

## Exact compact check

For (s=u^2), let (P_N(s)) be the integral on (0≤ t≤1) of the degree-(N) Taylor polynomial for (exp(-sQ(t))). For even (N), Taylor's signed remainder gives an upper bound for all nonnegative arguments. Thus (P_N(s)≥0), and

    L(u) ≤ sqrt(2/π) u P_N(s).

Each moment `∫ Q(t)^j dt` is rational: expand (t^{2j}(6-2t-t^2)^j/3^j) and integrate powers. The checker proves positivity of

    (29/50)² (157/50) / 2 − s P_N(s)²

on five intervals in (s), by expressing each polynomial on its interval in the nonnegative Bernstein basis. The closed intervals are [0,2], [2,4], [4,9], [9,16], and [16,25]. The corresponding Taylor degrees are 16,16,30,48,72. Each Bernstein coefficient is at least 1/10000, using only exact rational arithmetic.

For (u≥5), on (t≤1/2) compare (Q(t)) with (3t^2/2) and integrate the half-Gaussian up to infinity. On (t≥1/2), (Q(t)≥3/8) by monotonicity of ((2-t)t^2). The second contribution is at most (2exp(-75/8)), using monotonicity of (uexp(-3u^2/8)) there and (sqrt{2/π}<4/5). The total is below (1/sqrt3+2exp(-75/8)<29/50), with the rational comparisons in the replay.

## Replay

* `lake env lean AngularQuartic.lean`, Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. SHA-256 `55768d73b5cbcb18bb5319a40c04ed57001f2115c8c995cfa6b057b7ae579403`; the printed theorems use only standard axioms.
* `python replay-angular-quartic-bernstein.py` checks all five compact boxes and the tail constants.

This does not certify the final joint endpoint comparison or the complete large-tilt theorem in Lean.
