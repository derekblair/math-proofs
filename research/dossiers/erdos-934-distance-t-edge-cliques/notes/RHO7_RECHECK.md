# RHO7_RECHECK.md: recheck of all earlier claims after the T_GEN (1.2) correction (round 7)

Written 2026-12-06 (PST). **Credit:** the independent AI verifier found the error (verify/VERDICT7.md, GAP 1).

**The error.** T_GEN (1.2) stated |g − x| ≤ c_Δ + 3ρ(v) + 3ρ(w). The exact residual from points x with max(d(v,x), d(w,x)) = t+1 is 4N_{t−1,t+1} + 3N_{t+1,t−1} − 1.5N_{t+1,t} − 0.5N_{t,t+1} + 0.25N_{t+1,t+1}. An x at distance t−1 from v and t+1 from w contributes 4, and the 3+3 form is exceeded at 973 of 100,419 audited pairs. The correct bound is c_Δ + 3ρ(v) + 4ρ(w). So Err_G carries 7ρ̄ instead of 6ρ̄, and the t = 3 constant 124.2 becomes 124.2·7/6 ≈ 144.9. This was inherited by every round since T_GEN.

**Fix.** Every budget script now uses the corrected constant: tstab_budget.py, weighted/weighted_budget.py, l2/l2_budget.py, gen_t/tstab_t_budget.py (and with it tstab_t_odd, t_table, uniform_ct, sharp/split), gen_t/split_table.py, tgl2/tgl2_budget.py, sqf/sqf_budget.py. Logs: scripts/rho7_logs/. The t = 3 numbers are reproduced by scripts/rho7_logs/recheck_t3.py (run from scripts/).

## Result: every previously claimed constant still holds

| claim | before (6ρ̄) | after (7ρ̄) | status |
|---|---|---|---|
| t=3, 10⁻⁴⁴ (ζ = ε^{2/3}) | ε₀ 10^-43.55, −0.1375 | ε₀ 10^-43.71, −0.092 | holds |
| t=3, 10⁻³⁶ (ζ = ε^{0.832}) | ε₀ 10^-35.36, −0.241; DS-3 tolerance ≈123 | ε₀ 10^-35.48, −0.200; DS-3 tolerance ≈106.7 | holds |
| t=3 WEIGHTED 10⁻¹⁷ (θ = 1/5) | ε₀ 10^-16.54, −0.375 | ε₀ 10^-16.60, −0.338; K₃ = 132: −0.023 (break-even ≈141) | holds |
| t=3 L2 10⁻¹¹ (η₁ = 1/20, K₃ = 44) | ε₀ 10^-10.57, −0.501; break-even 126.69 | ε₀ 10^-10.61, −0.470; break-even 116.5; K₃=20.01: 10^-10.30, −0.708; 3×20.01: −0.345 | holds (matches VERDICT7) |
| T_GEN table c₄…c₁₂ (10⁻³⁹ … 10⁻⁷⁵) | thresholds 10^-37.96 … | 10^-38.10, -44.04, -46.62, -52.72, -55.35, -61.56, -64.26, -70.97, -74.03 | all hold; margin < 1 order at t=4 (0.90), 5 (0.96), 12 (0.97); budgets at quotes −0.080, −0.021, −8.8e-7 |
| T_GEN uniform 10^{−(4.4t+25)}, 4 ≤ t ≤ 200 | | worst normalised −0.296 (t=5) | holds |
| TGEN_L2 10^{−(1.25t+7)} and quotes | thresholds t=4: 10^-10.78 | 10^-10.83 (t=4), -12.37, -13.16, -18.05 (t=10); uniform worst −0.620 (t=5) | holds (matches VERDICT7) |
| SQRT_FREE 10^{−(0.62t+8)} and quotes | | ε₀ shifts ≤ 0.005 in the exponent; uniform worst −0.71491 (t=21) | holds (VERDICT7 certified) |
| SHARP uniform 10^{−(4.3t+24)} (candidate) | worst −0.10 (t=53) | worst −0.097 (t=51) | holds |
| SPLIT per-t c₄…c₁₂ and uniform (candidate) | | same quotes; uniform worst −0.136 (t=55) | holds |
| t=3 SPLIT 10⁻³⁵ / 10⁻⁴³ (candidate) | −0.061 at 10⁻³⁵ | −0.004 at 10⁻³⁵ (very thin); ε₀ 10^-43.05 | holds (thin) |

Nothing claimed has to be withdrawn. The per-t thresholds of the first (SHARP-only) sharpening in the paper are still from the 6ρ̄ budget, and only its uniform constant was rerun.
