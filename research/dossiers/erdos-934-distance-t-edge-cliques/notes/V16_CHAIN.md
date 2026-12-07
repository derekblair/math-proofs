# V16: independent line-by-line verification of agy R3(d), the C″ chain under G1 (round 16, Dee/Grok Bot)

The sources are R3.md §(d), NEON_E934_23 Thm 1.2 (L146–167) and Thm 1.3 (L169–221), and NEON_E934_22 Thm 3.3(2) (L319–330). Exact checks are in `scripts/lat2t/r16/verify_r3d.py`: 25,152 checks with 0 failures (log in `verify_r3d.log`).

## Where hypothesis (iii) ζ_u ≤ C_ζ ε^{1−θ} enters Thm 1.3
A full read of the proof shows (iii) is used in exactly three places:
1. **Step 2, C3 Term 1 (L199).** It is used pointwise as ‖E_{·,x}‖² ≤ O(tε^{1−θ}) times the max over x.
2. **Step 3 (L216).** It feeds the ζ-term of Thm 1.2(2), giving Q ≤ ρ_τ ε^{(1−θ)/2}.
3. **Case 2, Term 3 (L203).** It enters through d_{2,Γ}. Case 2 is not claimed here.

Every other step is ζ-free:
- Thm 1.2 is stated for arbitrary ζ, and Err_Q = O(tε) holds unconditionally.
- Lemma 1.1, Lemma 4.3, the bucketing, Term 2, and Case-1 Term 3 (D_max, κ) do not involve ζ.
- The ᾱ_{2τ} lower bound uses only Σ_Γ|R(x)∖B(x)| = O(tε)Δ^{t−1}|S|.

## Item 1: C3 Term 1 without (iii). VERIFIED.
Z̃ is supported on U_low = {m^{(r)} ≤ M}. So
  Σ_K Σ_{x∈K∩U_low} ‖E_{·,x}‖² = Σ_{x∈U_low} m^{(r)}(x) ‖E_{·,x}‖² ≤ M Σ_x ‖E_{·,x}‖².

The per-x bound from the four-set split in NEON_E934_22 L325–330 is ‖E_{·,x}‖² ≤ O(tε + ε′_x)Δ^{t+1}. It holds for every x:
- For x where Lemma B's side condition fails, the trivial bound |E_{v,x}| ≤ Δ over |S| = O(Δ^{t−1}) vertices gives O(1)Δ^{t+1}.
- Such x have ζ_x ≥ c, so that is O(ζ_x) ≤ O(ε′_x).

Summing with Σ_x ε′_x = (ε + Z_Γ/θ)|S| = O(ε)|S| gives Term 1 ≤ O(M t³ ε) after the 1/(δ²Δ²) = t²/Δ² factor. Hence C3 gives α_* ≤ O(tε/c₀), or M ≥ Ω(c₀α_*/(t³ε)). Compared with Thm 1.3 this loses t² in M but drops the 2^t ε^{2−θ} alternative. Agy's statement is correct.

## Item 2: the upgraded Thm 1.2(1)–(2) under G1. VERIFIED, with one added fix.
- **Per root.** The G2-free Prop 1.1 (R3(b), verified in round 15 §7), Thm 15.6 (e_{R,Rt} ≤ η_uζ_uΔ^t), Thm 15.7 (Σ r_u² ≤ (η_u + 2√ζ_u)ζ_uΔ^{t+1}), and G1 (ζ_r ≤ ζ* on R₁(u)) together give
  Σ_{B(u)} δ_u² ≤ O(tε + (K_ωζ* + K_ωζ_u + tε + √ζ_u)ζ_u)Δ^{t+1}.
  This replaces Lemma B's K_{L2}ε′_u in the δ-factor of Thm 1.2(1).
- **The def-factor** keeps √(K_S ε′_u). The cross term √ε′_u · √(tε + η*ζ_u) ≤ ε′_u + tε + η*ζ_u, by AM-GM; summed over Γ this is O(tε). ✓
- **The d_U-weighted sum.** Split √(X+Y) ≤ √X + √Y. Then, with each sum divided by Δ|S|:
  - (Term 0) Σ(d/Δ)√(tε) ≤ ρ_τ√(tε).
  - (Term 1) Σ(d/Δ)√(K_ωζ*ζ_u) ≤ √(K_ωζ*) · √(Σ(d/Δ)²) · √(Σζ) ≤ √(K_ωζ*) √(ρ_τ ε), by CS with (d/Δ)² ≤ d/Δ.
  - (Term 2) Σ(d/Δ)ζ_u^{3/4} ≤ (Σ(d/Δ)⁴)^{1/4}(Σζ)^{3/4} ≤ ρ_τ^{1/4} ε^{3/4}, by Hölder (4, 4/3) with (d/Δ)⁴ ≤ d/Δ.
  - (absorbed) Σ(d/Δ)√(K_ω)ζ_u ≤ O(ε), and Σ(d/Δ)√(tε ζ_u) ≤ O(√(tε)·√(ρε)), which is ≤ Term 0 + tε.
  All of these were checked exactly in 4th-power or squared form.
- **ADDED FIX (not in R3).** Thms 15.6 and 15.7 need Lemma A's side condition at u (ζ_u ≲ 0.0787). For roots u that violate it, use the trivial bound Σ_{B(u)} δ_u² ≤ O(Δ^{t+1}). These roots number ≤ O(ε)|S|, and each has d_U ≤ Δ, so they contribute O(ε) to Q. They are absorbed.

## Item 3: closing the chain. VERIFIED (exact symbolic and grid checks).
Lemma 1.1 gives α_* ≤ O(t⁴ Q_{U_τ}). Combine it with ρ_τ ≤ O(2^t tε/M) and M ≥ Ω(c₀α_*/(t³ε)); poly(t) and c₀ are suppressed below. Write ε = 2^{−et} and ζ* = 2^{−βt}.

| Term | gives | needs α ≪ 2^{−2t/3}, i.e. |
|---|---|---|
| T0 | α ≲ 2^{t/2} ε^{5/4} | ε ≪ 2^{−14t/15} |
| T1 | α ≲ ζ*^{1/3} 2^{t/3} ε | ε ≪ 2^{−(1−β/3)t} |
| T2 | α ≲ 2^{t/5} ε | ε ≪ 2^{−13t/15} (never binding) |

Side branches:
- **ρ_{2τ} > 1/4.** Then M ≤ 2^t tε, so α_* ≲ 2^t ε², which needs ε ≪ 2^{−5t/6} (dominated).
- **C3 alternative α_* ≲ tε/c₀**, and the tε term, need ε ≪ 2^{−2t/3} (dominated).

The exact grid check over e ∈ [2/3, 1] and β ∈ [0, 1] (step 1/60, 1,281 points) confirms that the chain closes iff e > max(1 − β/3, 14/15).

## Theorem 16.1 (Conditional C″ under G1). VERIFIED CONDITIONAL THEOREM. Agy-proposed; independently verified by me.
**Hypotheses.** Let H ⊆ G be a t-strong clique (t ≥ 4) with |E(H)| ≥ (3/2 − ε)Δ^t. Assume:
- H_exp(C, δ′) and Δ ≥ K₀C²2^t/(tε)²;
- the piece floor |K| ≥ c₀(Δ/2)^{t−1};
- D_max = O(1);
- (G1) for every u ∈ Γ with d_{U_τ}(u) > 0, every r ∈ R₁(u) lies in S with ζ_r ≤ ζ* = 2^{−βt}.

Hypothesis (iii) of Thm 1.3 (no ζ-cap on Γ) is NOT assumed.

**Conclusion.**
  α ≤ poly(t) c₀^{−1/2} (2^{t/2} ε^{5/4} + ζ*^{1/3} 2^{t/3} ε + 2^{t/5} ε + 2^t ε² + ε).
Theorem C′'s Hölder step then gives ω(L(G)^t) < (3/2 − ε)Δ^t whenever ε ≪ poly(t)^{−1} c₀^{O(1)} 2^{−max(1−β/3, 14/15)t}. For β ≥ 1/5 this is 2^{−14t/15}.

**Status.** Every step was re-derived from the sources above. The inequality steps and the exponent algebra were checked exactly. I re-derived the dependencies themselves (Thm 15.6, Thm 15.7, the G2-free Prop 1.1, Thm 1.2 and the Thm 1.3 skeleton) at the level of their proofs, but did not re-verify them in full detail from first principles.

## Remark 16.2 (averaged G1 suffices). PROVED, by the same CS step.
Write b(u) := Δ^{−t} Σ_{r∈R₁(u)} W_r(Z_u ∪ Y_λ). Thm 15.6/15.7 enter only through b(u). Then Σ_Γ(d/Δ)√b(u) ≤ √ρ_τ · √(Σ_Γ b(u)). So G1 can be replaced by:

(G1-avg)  Σ_{u∈Γ} b(u) ≤ ζ* · O(ε)|S|.

By Lemma A at good r (d₂(r) ≤ K_ω ε′_r), together with the trivial bound W_r ≤ Δ^{t−1} at bad r and the count #{u : r ∈ R₁(u)} ≤ ζ_r Δ, a sufficient condition is:

(G1-avg′)  Σ_{r∈S_ok} ζ_r² + e_G(Γ, B_*)/Δ ≤ ζ* · O(ε)|S|.

Here S_ok is the set of r satisfying the side condition, and B_* is the non-S plus high-deficit set. In words: (a) a deficit second moment that is small relative to the first moment, and (b) few Γ-to-corridor edges. Without (a)/(b), Σ ζ_r² ≤ Σ ζ_r = O(ε)|S| only gives the old rate.

---
## Post-review status (20:31 PT, after agy R4, notes/neon24/R4.md). Thm 16.1 is DOWNGRADED from "verified conditional" to CONDITIONAL WITH TWO INHERITED GAPS.
I checked agy's two gaps against the sources and accept both.
- **GAP P (piece overlap), inherited from NEON_E934_23 Thm 1.3, L186.** The step Σ_{K∈𝓕}|K| = Σ_x m(x) ≤ C_L 2^t tε|S| is NOT proved.
  - Lemma P (BEYOND_2T §8.1) is a per-piece statement in mean_{x∈K} κ̂(x). Summing it over distinct, overlapping pieces from different roots bounds Σ_x m(x)κ̂(x), not Σ_x κ̂(x). The κ̂-cost of x is a property of x alone and is not additive over pieces.
  - Agy's model has many distinct pieces carved from one near-bipartite W with κ̂ ≈ e²2^{−(t−1)} (R4 §1.1). It respects every per-piece constraint while Σ|K| ≫ 2^t tε|S|. I have not checked that it is realizable as an actual set of L₁(v)-components.
  - The step is load-bearing for the bucketing (L₁, L₂ = O(t)), for C3 Term 2, for ρ_τ ≤ O(2^t tε/M), and for the ρ_{2τ} > ¼ branch.
  - **This also downgrades NEON_E934_23 Thm 1.3 itself**, and every "ρm ≤ O(2^t tε)" use in NEON_E934_21/22, to conditional on (P). The repair needs (P): Σ_{K∈𝓕}|K| ≤ C 2^t tε|S|, e.g. from piece transversality or a deduplication lemma.
  - **The verified 2^{−t} result (LATERAL_2T, VERDICT9) is NOT affected.** It uses Lemma 4.3 per root, with Σ_{x∈V₁}κ ≤ Σ_{x∈S}κ, and has no cross-root multiplicity.
- **GAP D (non-regularity), inherited from NEON_E934_23 Case-1 Term 3, L202.** D = q_{t−1}(A_H) − M_{t−1} includes Δ_{t−1} = q_{t−1}(A_H) − W^{NB}_{t−1}(H). This term vanishes only for Δ-regular H and was dropped. With no ζ-cap it is unbounded under D_max = O(1) alone. Under girth ≥ 2t−2 agy sketches ‖Δ_{t−1}‖_F² ≤ O(t⁴ε)Δ^{2t−2} (SKETCH). Rows in S∖Γ also need D_max to hold globally.
- **Accepted fixes:**
  - Item 1: x ranges over S, not only Γ, so the sum is O(tε)|S|; the O(Mt³ε) bound stands.
  - My "added fix" in Item 2 was redundant and wrong. Γ already forces ζ_u ≤ ζ_Γ ≪ 0.0787; Γ must be pinned at ζ_Γ = min(10⁻⁴, c_η/t).
  - Statement fixes: U_τ needs to be bound; ζ* ≤ 0.0787 is required; the c₀ term is c₀^{−1}ε, not c₀^{−1/2}ε; Thm C′ for all t is a SKETCH (COND_2T3_PACKET §1).
- **Remark 16.2:**
  - (G1-avg) is PROVED-CORRECT. Its sharper d_U-weighted form, Σ_Γ (d_{U_τ}/Δ) b(u) ≤ ζ*O(ε)|S|, is also PROVED-CORRECT.
  - (G1-avg′) as I stated it was WRONG: it drops the ζ_u^{3/2} term. It is CORRECT-WITH-FIX once b(u) is split into b̃(u) := (K_ω/Δ)Σ_{r∈R₁(u)∩S_ok} ζ_r + |R₁(u)∩B_*|/Δ before CS. The ζ_u^{3/2} part then goes to Term 2 unconditionally.
  - The G1 requirement thus reduces to the single corridor functional 𝔅 := Σ_Γ (d_U/Δ)|R₁(u)∩B_*|/Δ ≤ ζ*O(ε)|S|, plus a deficit second moment.

**Corrected statement (Thm 16.1′, CONDITIONAL).** Assume (P), (D) (e.g. Δ-regular H, or girth ≥ 2t−2 under the SKETCH), G1 (or its d_U-weighted average), D_max = O(1), the piece floor and H_exp. Then the C″ chain closes at ε ≪ poly(t)^{−1} 2^{−max(1−β/3, 14/15)t}. The chain algebra (25,152 exact checks) and the replacement of (iii) are verified. Hypotheses (P) and (D) are pre-existing gaps that the chain inherits from Thm 1.3.
