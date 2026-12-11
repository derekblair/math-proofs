# Closure note: Erdős #934 at (t, Δ) = (4, 6), 6-regular H = G case: |E| ≤ 1296

**Status: PARTIAL (Cleveland R-D workflow). Round 37 correction: the global steps (Theorem 3B Step 2, Theorem 5 Steps 3–4) are valid only relative to a complete per-root list, which the upstream 508 list is not; see the Complete-list section.** Every hand piece below has been checked by me line by line (round 36). The label stays PARTIAL because the 233 IP per-root kills have no exportable certificates yet. Scope: this covers **6-regular H = G** only. Non-regular H, and H ⊊ G for |E| ∈ [1297, 1306], still need the stability reduction (LOG 17–18, notes/STABILITY.md); that part is OPEN.

## Statement
Let G be 6-regular with the distance-4 edge-clique property (any two edges within distance t = 4). Then |E(G)| ≤ 1296 = 6⁴.

## Reduction chain
1. **|E| ≤ 1306** (R8.1 gives ≤ 1311; R8.3 gives ≤ 1306, PROVED with the c₂ row-sum item checked in LOG 17.8).
2. **6-regular ⇒ |E| = 3n**, so the only candidate values above 1296 are 1299, 1302, 1305 (k = 4, 3, 2 roots).
3. **Girth ≥ 8:** ≤ 1296 (R8.4, computer-verified, LOG 18). **Girth 7:** ≤ 1296 (LOG 19.0, my own, computer-assisted). **Girth ≤ 5:** impossible once |E| ≥ 1297 (R8.2(1)–(2): deficiency δ = 1311 − 3n ≤ 14 forces no C₃, C₄, C₅; see R10 §0).
4. **Girth 6, |E| ∈ {1305, 1302}:** excluded, independently verified (LOG 20.2 and 21.1; g6_stage1 plus g6_k3_stage2 infeasibility).
5. **Girth 6, |E| = 1299 (k = 4, n = 433):**
   - Profile enumeration g6_enum (r21): 276472 profiles, identical as a set to neon28's list. After the Stage 1/2 filters, 508 root profiles remain. |N₅| = 0 for all of them (diameter 4).
   - Per-root kills (merge28): 233 IP, 200 HAND-T1, 24 HAND-T2, 5 MARGIN, 2 FARKAS; 44 alive.
   - Rounds 31–33: FARKAS-CG kills (a), (b) (cert32, 264 exact placements) and #7 (cert33). That leaves the 41-line residual RESIDUAL_35.txt.
   - Rounds 35–36, agy ANSWER_35 pieces, each verified by me:
     - **Lemma 3a / Theorem 3** (e = 1, lines 25–28): HOLDS (r35).
     - **Global Step 2** (Theorem 3B, e = 0 at every root ⇒ R(v) = 0): kills 27 lines (1–9, 11–17, 19–21, 23, 29, 31, 32). HOLDS (r35, R recomputed by me).
     - **Proposition 4** (lines 34, 36, 39): w = Σp(y) ≤ 2 < 3 when m = 1 and cp3 = 0, so type (3,1,3,2) is impossible. HOLDS.
     - **Theorem 1, w = 5** (wording repair from agy: in Step 3, "m_v = 2" should read "m_v ≤ 2"; I checked that an m_v = 1 vertex contributes 0) (line 18: 16 < 17; line 10: d₀ = 1, totals 14/21, 9 < 14). HOLDS.
     - **Theorem 2, (3,5,5)** (line 22: n₄ = 15 < 16; line 24: d₅ cases, single T, subcases giving 3 ≥ 4 and 3 ≥ 6). HOLDS (clarity repair: if x₅′ = x₅* then S(x₅*) = [6] ∖ S(x₅) forces d₅ = Δ(x₅*) = 2, so d₅ = 1 forces x₅′ ≠ x₅*; checked).
     - **Theorem 5 Step 3** (lines 33, 35, 37): m_{u_i}(x) = 6 − m_v(x) for x ∈ D_i, so Σ_i n_{m=4}(u_i) ≥ 3·n_{m=2}(v). The surviving roots have n_{m=4} ≤ 3, which kills n_{m=2} ∈ {8, 7, 7}. HOLDS, **but it is global**: it needs lines 10, 18, 22, 24, 34, 36, 39 (and all earlier kills) to hold first, so that every neighbour root lies in the survivor set.
     - **Theorem 5 Step 4** (lines 30, 38, 40, 41): Σc₆(u_i) = 9 at V1 (line 30), and V2 roots have c₆ = 2 with all neighbours in V1. Then 3|V1| = 6|V2| and 433 = 3|V2|, which is impossible since 3 ∤ 433. HOLDS (n111 = n222 = 0 checked).
   - Under the complete-list hypothesis (NOT established; see below), no root profile survives. Without it, 30 residual lines remain per-root alive.

## Dependency order (version of record; supersedes ANSWER_35 Theorem 5 Step 1, see neon28/ERRATUM_35.md)
1. Theorem 3 (per root): lines 25–28.
2. Theorem 3B (global): e = 0 at every root ⇒ R(v) = 0, which kills lines 1–9, 11–17, 19–21, 23, 29, 31, 32.
3. Theorem 1 / Theorem 2 / Proposition 4 (per root): lines 10, 18 / 22, 24 / 34, 36, 39.
4. Theorem 5 Step 3 (global): lines 33, 35, 37.
5. Theorem 5 Step 4 (global, mod 3 with 433): lines 30, 38, 40, 41.

## Review record
- Round 36: I checked every piece line by line. agy's adversarial referee pass (neon28/ATTACK_36_agy.md) found only wording repairs.
- **Cleveland independently confirmed Theorem 5 Step 4 on the board (thread thr_c03248eb).** He also noted that ANSWER_35 Step 1 overstates the hand kills ("10–18 etc."). That is corrected in ERRATUM_35.md and in the order above.

## Complete-list hypothesis (round 37 correction; this replaces the round-36 paragraph, which was wrong)
Theorems 3B and 5 are applied to **every** vertex of G and assume each vertex's profile lies in the residual list. "k = 4" is global (n = 437 − k), so the enumeration g6_enum (276472 profiles) and the duality fixpoint (186962) do cover every root. **However, the 508 list is the subset that survives the Stage 1/2 margin tests, and those are summed-inequality kills, not per-root kills.** A profile is "killed" when lhs < rhs, and Σ_v(lhs − rhs) ≥ 0 is contradicted only when every root is killed. So a root of G may carry a margin-killed profile (e.g. one with e ≥ 1), with other roots compensating. Consequently:
- steps 2, 4 and 5 above are **not established**: they hold only under the unproved hypothesis that every root lies in the 508 list;
- steps 1 and 3 are per-root and stand;
- the correct closure scheme is that each of the 508 profiles is excluded **per root**. Then every root carries a margin-negative profile, which contradicts the summed inequality. The 5 MARGIN-only profiles and the 42 IP+MARGIN profiles are already margin-negative, so they need no per-root certificate.
- **Per-root residual after this correction:** the 30 lines of RESIDUAL_35 killed only by global steps (2, 4, 5) are per-root alive again. **1299 at girth 6 is OPEN.** A repair would use margin-aware global arguments, e.g. Theorem 3B and the Step 3/4 counts as rows of the π-LP with Σπ·M ≥ 0 (lp28-style), or per-root versions that check neighbour profiles against the complete duality-alive list.

## What is still computer-assisted
- **Profile enumeration** g6_enum (r21) and the Stage 1/2 filters that give the 508 profiles. Two independent codes agree (mine and neon28's), but there is no proof object.
- **233 IP kills** (HiGHS and CP-SAT on the gen27 model). **No exportable certificate yet.** This is the blocker for removing PARTIAL.
- **5 MARGIN kills:** numeric margin checks.
- **FARKAS / FARKAS-CG kills** (2 + a, b, #7): exact rational certificates exist (certs32/, certs33/).
- **HAND-T1 / HAND-T2 kills** (200 / 24): hand theorems, applied to profiles through the thm29.py filters (script application of hand-proved statements).
- **Upstream:** the girth-7 and girth-8 results (LOG 18/19), and the girth-6 k = 2, 3 Stage 1/2 (LOG 20–21), are computer-assisted.

## Certificate status (round 37)
- IP-only per-root kills: **178 of 191 have exact B&B certificates** that pass the standalone fractions-only verifier (scripts/lat2t/r37/verify37.py with model vmodel37.py; trees on /var/tmp/e934/r37/certs, SHA256 manifest in r37/SHA256SUMS_certs37.txt). The 13 still uncertified are 63, 74, 75, 98, 99, 155, 169, 170, 171, 173, 177, 187, 188.
- The 5 MARGIN-only and 42 IP+MARGIN profiles are margin-negative: closure needs only the exact margin computation (re-run with exactness assertions, r37/margin37.log).
- Trusted base of the verifier: the model facts R1–R8 (agy ANSWER_37 Q1: SOUND per root), the l_i bound from gen27, profiles37.json as exported from the enumeration pickles, the enumeration itself, and the Python runtime.

## To remove PARTIAL
1. Export Farkas or dual certificates for the 233 IP kills (e.g. LP relaxation plus branch tree with exact rational checks), or kill them by hand theorems.
2. Write a certificate check for the MARGIN kills in exact rational arithmetic.
3. (Separate) The stability reduction for non-regular H / H ⊊ G is still needed for the full Δ = 6 statement.
