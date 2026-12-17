# Adversarial Review 2 of `theory/NOTE_ore_beta.md`

Target: Claimed theorem `|E(H)| <= (2991/10000) sigma_G(H)^2` for bipartite strong cliques `H <= G`,
verified against `theory/refs/kmp.txt` (Lemma 2.2), `theory/refs/fp.txt` (Thm 1.9), and certificates
`theory/sc/cert.py` and `theory/sc/cert2.py`.

## Item-by-item audit

1. **Step 1 (`f_y <= Delta(F)`, summation identity, `Pi`) — OK.**
   - `f_u = deg_F(u) <= Delta(F) = Delta_F` holds for every `u in B = V(F)` (`B_X` and `B_Y`).
   - For `xy in E(F)` (`x in B_X, y in B_Y`), `x, y notin N_G[v]` and `dist_{L(G)}(va, xy) <= 2` force
     `ax` or `ay in E(G)` for every `a in A`, giving `Delta <= |N_G(y) cap A| + |(N_G(x) cap A)\N_H(x)| + h_x`.
   - Summing over `xy in E(F)` weights each `y in B_Y` by `f_y` and `x in B_X` by `f_x`, yielding
     `Delta E <= Delta_F Pi + sum_{x in B_X} h_x f_x`.
   - `Pi = |E_G(A, B_Y)| + |E_G(A, B_X)\E(H)|` is exact in (1): `A <= Y` is `H`-independent (`|E_H(A)| = sum_{a in A} deg_H(a)`),
     `A cap B = empty`, `B_X cap B_Y = empty`, and `E_G(A, B_Y) cap E(H) = empty` (both in `Y`), so every edge of `Pi`
     is a distinct `G\H`-edge incident to `A`. Step 2 (`(p^2 h + q^2 f)(h+f) - hf = (ph-qf)^2 >= 0`, `S`-coeff `+Delta/Delta_F > 0`) is exact.

2. **Step 3 (KMP one-step on `F`, `Gamma` monotonicity, `sigma_F <= sigma - Delta`) — OK.**
   - `F = H[B]` is bipartite; since `t = 2`, any `G`-edge witnessing `dist_{L(G)}(e1, e2) <= 2` for `e1, e2 in E(F)`
     has both endpoints in `V(F) = B`, so `E(F)` is a clique in `L(G[V(F)])^2` (`G[V(F)] = G[B]`, `sigma_F = sigma_{G[B]}(F)`).
   - Each `a in A` hits `x` or `y` for `xy in E(F)` and `A cap B = empty`, so `deg_{G[B]}(x)+deg_{G[B]}(y) <= deg_G(x)+deg_G(y)-Delta`,
     hence `sigma_F <= sigma - Delta`. Also `Delta_F <= Delta` and (`E >= 1`) `Delta_F <= sigma_F - 1 < sigma_F`.
   - KMP (2.1)–(2.7) + `(p,q)` applied to `(G[V(F)], F)` uses only `|E(F')| <= beta_0 sigma_{G[B']}(F')^2 <= beta_0(sigma_F - Delta_F)^2`
     monotonically (it never needs `P_{beta_0} >= 0`), and `(G[V(F)])[B'] = G[B']`.
   - With `u = s - Delta_F > 0`, `Gamma(Delta_F, s) = Delta_F u + Delta_F^2/(1 + Delta_F^2/(beta_0 u^2))` is strictly
     increasing in `u > 0`, hence in `s > Delta_F`, giving `E <= Gamma(Delta_F, sigma_F) <= Gamma(Delta_F, sigma - Delta)`.

3. **Induction well-foundedness — OK** *(minor expositional note)*.
   - Statement `P(m)`: for all finite simple graphs `G` and bipartite `H <= G` with `|E(H)| = m` and `E(H)` a clique in `L(G)^2`,
     `|E(H)| <= beta_0 sigma_G(H)^2`. Strong induction on `m`: `v notin B` (`deg_H(v) = Delta >= 1`) gives `E < m`,
     and inside Step 3 (`E >= 2`), `v' notin B'` (`deg_F(v') = Delta_F >= 1`) gives `|E(F')| < E < m`.
   - Minor note: `|E(F')| = 0` can arise in Step 3; base `m = 0` (`0 <= 0` with `sigma_G(H) = 0`) is trivially true
     and should be stated explicitly alongside `m = 1` (same omission as KMP).

4. **Normalisation, domain, and certificates (`cert.py`, `cert2.py`) — OK** *(minor wording notes)*.
   - Dividing (4) and Step 3 by `sigma^2` exactly produces `Phi(t,d,eps) <= beta_0` on `0 < t < 1`, `0 < d <= t`,
     `d < 1-t`, `0 <= eps <= U(t,d)`. All constraints are proved (`2d < t + (1-t) = 1 => d < 1/2`, so `[0,1]x[0,1/2]` covers the domain).
   - `cert.py`: all bound evaluations are exact `Fraction` (floats only choose a rational `E0 >= 0`). Monotonicity
     (`psi` dec. in `k`, inc. in `c`; `d^2 X/(d^2+X)` inc. in `d, X > 0`) and strict concavity `psi''(E) = -2kc^2/(c+E)^3 < 0`
     make the tangent bound rigorous for any `E0 >= 0`. Re-run verified: `beta = 2991/10000` certified in 39,941 boxes (depth 26, max leaf `0.2990999992`).
   - Empty-box test `d0 >= min(t1, 1-t0)` (`cert.py:32`, `cert2.py:47`, `NOTE:71`): boxes with `d0 == t1 < 1/2` are
     not strictly empty — they meet the boundary `d = t` (`Delta_F = Delta`) at the single corner `(t1, t1)`. Lemma C
     still holds because every `(t, t)` (`0 < t < 1/2`) lies in adjacent non-discarded closed boxes (`t1 > t >= d0`, `d0 <= t < 1-t0`).
     Tightening to `d0 > t1 or d0 >= 1-t0` also certifies `2991/10000` (39,977 boxes, depth 26).
   - `cert2.py`: `nextafter` outward rounding, exact dyadic splits (`dep <= 120`), `den_.lo <= 0` fallback `min(d^2, X)`,
     and conservative `pen_lo` are all sound; verified at `3/10` (595,561 boxes, depth 32; `2991/10000` stopped after ~90s to respect CPU budget).
   - Non-blocking typos in `NOTE_ore_beta.md`: line 14 cites "FP Thm 1.5" (it is FP Thm 1.9 = KMP Thm 1.5; line 10 "FP Conj. 1.4"
     is FP Conj. 1.8); line 61 quotes numerical sup `0.2990594` at `(0.4291, 0.3635)`, whereas at `beta_0 = 0.2991`
     `Phi(0.429502, 0.362675, 0.087135) = 0.29906022` (still `< 0.2991`).

5. **Edge cases — OK.**
   - `E = 0`: handled directly (`Delta(sigma-Delta) <= sigma^2/4 < beta_0 sigma^2`, `Pi >= 0`).
   - `E = 1`: `Delta_F = 1`, `sigma_F >= 2`, `Gamma(1, sigma_F) >= sigma_F - 1 >= 1`, `Delta_F < sigma_F <= sigma - Delta`.
   - `Delta_F = 1` with `E >= 2`: KMP one-step works verbatim on matching `F`.
   - Small `sigma`: `m = 1 => sigma >= 2`, `1 <= 4 beta_0`; `m >= 2, E >= 1 => sigma >= Delta + 2 >= 3`.
   - `Delta = sigma/2` (`t = 1/2`) and `Delta > sigma/2` (`t > 1/2`): both covered (`d < 1-t <= 1/2`). Isolated vertices in `H`/`F` are harmless.

6. **Sanity tests — OK.**
   - Checked 217 explicit bipartite strong cliques (`C_5` blow-ups with 4-part bipartite `H`, `K_{a,b}` with extra `G`-edges,
     star + `E=1` edge with `Delta_F=1` and `Delta > sigma/2`, Fano incidence graph + `K_7`, 200 random dense instances):
     every instance satisfied (1)–(4), `sigma_F <= sigma - Delta`, `Delta_F < sigma_F`, `E <= Gamma(Delta_F, sigma_F) <= Gamma(Delta_F, sigma-Delta)`,
     and `|E(H)|/sigma^2 <= 0.25 < beta_0`.

## Verdict

SURVIVES
