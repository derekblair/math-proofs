# ERRATUM to ANSWER_35_agy.md (round 37)

**Version of record: `notes/CLOSURE_1299.md`.** Where the two disagree, CLOSURE_1299.md wins.

## 1. Step 1 of Theorem 5 overstates the hand kills
ANSWER_35 Theorem 5 Step 1 says that "Lines 10–18, 20–28, 34, 36, and 39" are eliminated by Theorems 1, 2, 3 and Proposition 4. That is wrong. The single-root theorems kill only these lines:
- Theorem 3 (e = 1, via Lemma 3a): lines 25–28.
- Theorem 1 (w = 5): lines 10, 18.
- Theorem 2 ((3,5,5)): lines 22, 24.
- Proposition 4 ((3,1,3,2) impossible at cp3 = 0): lines 34, 36, 39.

Lines 11–17, 20, 21 and 23 are **not** hand kills. They die in Step 2 by R(v) ≠ 0 (I recomputed R; round 35), together with lines 1–9, 19, 29, 31, 32. Step 1 only needs the e = 1 lines dead, so the logic of Step 2 is unaffected.

## 2. Correct dependency order
1. **Theorem 3** kills lines 25–28. After this, no listed profile has e ≥ 1.
2. **Theorem 3B** (global): every root has e = 0, so R(v) = Σ_i e(u_i) = 0. This kills lines 1–9, 11–17, 19–21, 23, 29, 31, 32 (23 lines).
3. **Per-root Theorem 1, Theorem 2, Proposition 4** kill lines 10, 18, 22, 24, 34, 36, 39.
4. **Theorem 5 Step 3** (global; needs 1–3) kills lines 33, 35, 37.
5. **Theorem 5 Step 4** (global, the mod-3 argument with 433; needs 1–4) kills lines 30, 38, 40, 41. Cleveland independently confirmed this step (board thread thr_c03248eb).

## 3. Open caveat found in round 37 (affects steps 2, 4 and 5 above)
Theorem 5's hypothesis is that every vertex of G has its profile in RESIDUAL_35.txt. Theorem 3B's use in Step 2 needs the same thing. The upstream list does not meet this hypothesis. The 508 profiles are the duality-alive profiles that **survive the Stage 1/2 margin tests** (r21/r23). Those tests kill a profile when lhs < rhs. That is a **summed** inequality: Σ_v (lhs − rhs) ≥ 0 is contradicted only if *every* root is killed (r21/g6_stage1.py header; merge28 marks MARGIN "not per-root"). So a root of G may carry a margin-killed profile, for example one with e ≥ 1, as long as other roots compensate. Consequences:
- "every root has e = 0" is not established;
- Steps 2, 4 and 5 are valid only relative to the complete-list hypothesis;
- the per-root kills (steps 1 and 3: Theorems 1, 2, 3, Proposition 4) are unaffected.

What closure actually needs: every one of the 508 profiles must be excluded **per root**, or by the summed margin. Then every root carries a margin-negative profile, which contradicts the summed inequality. Repairing the global steps needs a margin-aware argument, e.g. Theorem 3B and Step 3/4 counts as rows in the π-LP with Σπ·M ≥ 0 (lp28-style), or per-root versions that check neighbour profiles against the complete duality-alive list instead of the survivor list.
