import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import MathProofs.ErdosGyarfas.LinearC3.Cert.GenK33A
import MathProofs.ErdosGyarfas.LinearC3.Cert.GenK33B
import MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3A
import MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3B
import MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3C
import MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3D
import MathProofs.ErdosGyarfas.LinearC3.Cert.Char2
import MathProofs.ErdosGyarfas.LinearC3.Cert.Char5
import MathProofs.ErdosGyarfas.LinearC3.Cert.Char7
import MathProofs.ErdosGyarfas.LinearC3.Cert.Char13_19_31
import MathProofs.ErdosGyarfas.LinearC3.Cert.Char3K33
import MathProofs.ErdosGyarfas.LinearC3.Cert.Char3Q3A
import MathProofs.ErdosGyarfas.LinearC3.Cert.Char3Q3B
import MathProofs.ErdosGyarfas.LinearC3.Sharpness

/-!
# Sharp dyadic cycle bound `32` for all linear `C₃` lifts of `K₃,₃` and `Q₃`

Main public theorems assembling all machine-checked certificates and sharpness witnesses:

1. **Linear `C₃` bound (all fields, all vector spaces):** For any field `K`, any
   `K`-vector space `V`, and any `K`-linear map `T : V →ₗ[K] V` with `T³ = I`, every
   regular voltage lift of `K₃,₃` or `Q₃` by `V ⋊_T C₃` (including disconnected lifts)
   contains a simple cycle of length `4`, `8`, `16`, or `32` (`k33_linear_c3_bound`,
   `q3_linear_c3_bound`, `k33_linear_c3_isCycle`, `q3_linear_c3_isCycle`).
2. **Coprime-order abelian group extension:** The same bound holds for any additive
   abelian group `A` on which multiplication by `3` is bijective and multiplication by
   `{2, 5, 7, 13, 19, 31}` is injective — in particular, any finite abelian group `A`
   whose cardinality is coprime to `2 * 3 * 5 * 7 * 13 * 19 * 31` — and any automorphism
   `T` of `A` with `T³ = I` (`k33_coprime_abelian_c3_bound`, `q3_coprime_abelian_c3_bound`).
3. **Scalar-translation corollary:** Any scalar `ω ∈ K` with `ω³ = 1` acting on any
   `K`-vector space `V` (`k33_scalar_translation_bound`, `q3_scalar_translation_bound`).
4. **Connected sharpness at `32`:** Both `K₃,₃` and `Q₃` have connected regular voltage
   lifts by `𝔽_p ⋊_ω C₃` (`p = 139, ω = 42` on `2,502` vertices for `K₃,₃`;
   `p = 103, ω = 46` on `2,472` vertices for `Q₃`) with no simple cycle of length
   `4`, `8`, or `16`, and a simple cycle of length `32` (`k33_sharpness_32`,
   `q3_sharpness_32`).
-/

namespace EGLinearC3

/-! ## Certificate bundles and metadata coverage proofs -/

def genK33All : List GenCert := genK33A ++ genK33B
def genQ3All : List GenCert := genQ3A ++ genQ3B ++ genQ3C ++ genQ3D
def char3Q3All : List Jordan3Cert := char3Q3A ++ char3Q3B

theorem genK33All_ok : ∀ c ∈ genK33All, checkGenCert .k33 c = true := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact genK33A_all_ok c h
  · exact genK33B_all_ok c h

theorem genQ3All_ok : ∀ c ∈ genQ3All, checkGenCert .q3 c = true := by
  intro c hc
  unfold genQ3All at hc
  simp only [List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  · exact genQ3A_all_ok c h
  · exact genQ3B_all_ok c h
  · exact genQ3C_all_ok c h
  · exact genQ3D_all_ok c h

theorem char3Q3All_ok : ∀ c ∈ char3Q3All, checkJordan3Cert .q3 c = true := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact char3Q3A_all_ok c h
  · exact char3Q3B_all_ok c h

/-- Computable test matching `BaseKind.IsCanonicalQ r q` for `q < 3^r`. -/
def isCanonicalQBool (r q : ℕ) : Bool :=
  match BaseKind.firstNonzeroDigit r q with
  | none => true
  | some k => BaseKind.qDigit q k == 1

private theorem isCanonicalQBool_of_isCanonicalQ {r q : ℕ}
    (h : BaseKind.IsCanonicalQ r q) : isCanonicalQBool r q = true := by
  unfold isCanonicalQBool
  cases hfd : BaseKind.firstNonzeroDigit r q with
  | none => rfl
  | some k => exact beq_iff_eq.2 (h.2 k hfd)

-- Metadata-only coverage checks (pure `q`/`mask` inspection, zero `nodes` unfolding).
private theorem genK33_cover_bool :
    allLt 81 (fun q => !isCanonicalQBool 4 q || genK33All.any (fun c => c.q == q)) = true := by
  decide

private theorem genQ3_cover_bool :
    allLt 243 (fun q => !isCanonicalQBool 5 q || genQ3All.any (fun c => c.q == q)) = true := by
  decide +kernel

private theorem char3K33_cover_bool :
    allLt 81 (fun q => !isCanonicalQBool 4 q || char3K33.any (fun c => c.q == q)) = true := by
  decide +kernel

private theorem char3Q3_cover_bool :
    allLt 243 (fun q => !isCanonicalQBool 5 q || char3Q3All.any (fun c => c.q == q)) = true := by
  decide +kernel

private theorem genK33_mask_char2_bool :
    genK33All.all (fun c => (c.mask >>> 0) % 2 == 0 || char2K33.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genQ3_mask_char2_bool :
    genQ3All.all (fun c => (c.mask >>> 0) % 2 == 0 || char2Q3.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genK33_mask_char5_bool :
    genK33All.all (fun c => (c.mask >>> 2) % 2 == 0 || char5K33.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genQ3_mask_char5_bool :
    genQ3All.all (fun c => (c.mask >>> 2) % 2 == 0 || char5Q3.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genK33_mask_char7_bool :
    genK33All.all (fun c => (c.mask >>> 3) % 2 == 0 || char7K33.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genQ3_mask_char7_bool :
    genQ3All.all (fun c => (c.mask >>> 3) % 2 == 0 || char7Q3.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genK33_mask_char13_bool :
    genK33All.all (fun c => (c.mask >>> 4) % 2 == 0 || char13K33.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genQ3_mask_char13_bool :
    genQ3All.all (fun c => (c.mask >>> 4) % 2 == 0 || char13Q3.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genK33_mask_char19_bool :
    genK33All.all (fun c => (c.mask >>> 5) % 2 == 0 || char19K33.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genQ3_mask_char19_bool :
    genQ3All.all (fun c => (c.mask >>> 5) % 2 == 0 || char19Q3.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genK33_mask_char31_bool :
    genK33All.all (fun c => (c.mask >>> 6) % 2 == 0 || char31K33.any (fun d => d.q == c.q)) = true := by
  decide

private theorem genQ3_mask_char31_bool :
    genQ3All.all (fun c => (c.mask >>> 6) % 2 == 0 || char31Q3.any (fun d => d.q == c.q)) = true := by
  decide

/-! ## Generic lookup and mask-dispatch helpers -/

private theorem exists_of_cover_bool {α : Type*} (getQ : α → ℕ) (r : ℕ) (l : List α)
    (hcov : allLt (3 ^ r) (fun q => !isCanonicalQBool r q || l.any (fun c => getQ c == q)) = true)
    {q : ℕ} (hcanon : BaseKind.IsCanonicalQ r q) :
    ∃ c ∈ l, getQ c = q := by
  have hq := (allLt_eq_true_iff _ _).1 hcov q hcanon.1
  have hcb := isCanonicalQBool_of_isCanonicalQ hcanon
  rw [hcb] at hq
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hq
  exact hq

private theorem exists_of_mask_bool {α : Type*} (getQ : α → ℕ) (bit : ℕ)
    (genL : List GenCert) (charL : List α)
    (hcov : genL.all (fun c => (c.mask >>> bit) % 2 == 0 || charL.any (fun d => getQ d == c.q)) = true)
    {c : GenCert} (hc : c ∈ genL) (hbit : (c.mask >>> bit) % 2 ≠ 0) :
    ∃ d ∈ charL, getQ d = c.q := by
  have h := List.all_eq_true.1 hcov c hc
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with h0 | hex
  · exact absurd h0 hbit
  · exact hex

private theorem tor_of_charP {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} [CharP K p] (v : V) : p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul K p v, CharP.cast_eq_zero K p, zero_smul]

private theorem maskInj_of_charP_avoid {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {qChar : ℕ} [CharP K qChar] {mask : ℕ}
    (h2 : qChar = 2 → (mask >>> 0) % 2 = 0)
    (h3 : qChar = 3 → (mask >>> 1) % 2 = 0)
    (h5 : qChar = 5 → (mask >>> 2) % 2 = 0)
    (h7 : qChar = 7 → (mask >>> 3) % 2 = 0)
    (h13 : qChar = 13 → (mask >>> 4) % 2 = 0)
    (h19 : qChar = 19 → (mask >>> 5) % 2 = 0)
    (h31 : qChar = 31 → (mask >>> 6) % 2 = 0) :
    MaskInj V mask := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hb
    have hne : qChar ≠ 2 := fun h => by have := h2 h; omega
    exact mulInj_of_mulBij (mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 2) hne)
  · intro hb
    have hne : qChar ≠ 3 := fun h => by have := h3 h; omega
    exact mulInj_of_mulBij (mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 3) hne)
  · intro hb
    have hne : qChar ≠ 5 := fun h => by have := h5 h; omega
    exact mulInj_of_mulBij (mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 5) hne)
  · intro hb
    have hne : qChar ≠ 7 := fun h => by have := h7 h; omega
    exact mulInj_of_mulBij (mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 7) hne)
  · intro hb
    have hne : qChar ≠ 13 := fun h => by have := h13 h; omega
    exact mulInj_of_mulBij (mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 13) hne)
  · intro hb
    have hne : qChar ≠ 19 := fun h => by have := h19 h; omega
    exact mulInj_of_mulBij (mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 19) hne)
  · intro hb
    have hne : qChar ≠ 31 := fun h => by have := h31 h; omega
    exact mulInj_of_mulBij (mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 31) hne)

/-- Unified canonical-`q` dispatcher across all field characteristics. -/
private theorem canonical_linear_dispatch (B : BaseKind)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (genL : List GenCert) (hgen_ok : ∀ c ∈ genL, checkGenCert B c = true)
    (hgen_cov : allLt (3 ^ B.numChords)
      (fun q => !isCanonicalQBool B.numChords q || genL.any (fun c => c.q == q)) = true)
    (c2L : List QuadCert) (hc2_ok : ∀ d ∈ c2L, checkQuadCert B 2 d = true)
    (hc2_cov : genL.all (fun c => (c.mask >>> 0) % 2 == 0 || c2L.any (fun d => d.q == c.q)) = true)
    (c3L : List Jordan3Cert) (hc3_ok : ∀ d ∈ c3L, checkJordan3Cert B d = true)
    (hc3_cov : allLt (3 ^ B.numChords)
      (fun q => !isCanonicalQBool B.numChords q || c3L.any (fun c => c.q == q)) = true)
    (c5L : List QuadCert) (hc5_ok : ∀ d ∈ c5L, checkQuadCert B 5 d = true)
    (hc5_cov : genL.all (fun c => (c.mask >>> 2) % 2 == 0 || c5L.any (fun d => d.q == c.q)) = true)
    (c7L : List TripleCert) (hc7_ok : ∀ d ∈ c7L, checkTripleCert B 7 d = true)
    (hc7_cov : genL.all (fun c => (c.mask >>> 3) % 2 == 0 || c7L.any (fun d => d.q == c.q)) = true)
    (c13L : List TripleCert) (hc13_ok : ∀ d ∈ c13L, checkTripleCert B 13 d = true)
    (hc13_cov : genL.all (fun c => (c.mask >>> 4) % 2 == 0 || c13L.any (fun d => d.q == c.q)) = true)
    (c19L : List TripleCert) (hc19_ok : ∀ d ∈ c19L, checkTripleCert B 19 d = true)
    (hc19_cov : genL.all (fun c => (c.mask >>> 5) % 2 == 0 || c19L.any (fun d => d.q == c.q)) = true)
    (c31L : List TripleCert) (hc31_ok : ∀ d ∈ c31L, checkTripleCert B 31 d = true)
    (hc31_cov : genL.all (fun c => (c.mask >>> 6) % 2 == 0 || c31L.any (fun d => d.q == c.q)) = true)
    (act : C3Action V) (q : ℕ) (hcanon : BaseKind.IsCanonicalQ B.numChords q)
    (a : Fin B.numChords → V) :
    HasSmallDyadicCycle
      (voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords q i⟩ : SemidirectC3 act)))
        (gaugedVoltage_symm B _)).Adj 32 := by
  obtain ⟨qChar, hqChar⟩ := CharP.exists K
  by_cases hq3 : qChar = 3
  · subst hq3
    obtain ⟨d, hd_mem, hd_q⟩ := exists_of_cover_bool Jordan3Cert.q B.numChords c3L hc3_cov hcanon
    rw [← hd_q] at hcanon ⊢
    exact checkJordan3Cert_sound B (tor_of_charP (K := K)) act d (hc3_ok d hd_mem) hcanon a
  · have h3bij : MulBij V 3 := mulBij_of_charP_ne (K := K) (by decide : Nat.Prime 3) hq3
    obtain ⟨c, hc_mem, hc_q⟩ := exists_of_cover_bool GenCert.q B.numChords genL hgen_cov hcanon
    by_cases hq2 : qChar = 2
    · subst hq2
      by_cases hb : (c.mask >>> 0) % 2 = 0
      · have hmask : MaskInj V c.mask := maskInj_of_charP_avoid (K := K)
          (fun _ => hb) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [← hc_q] at hcanon ⊢
        exact checkGenCert_sound B act c (hgen_ok c hc_mem) h3bij hmask hcanon a
      · obtain ⟨d, hd_mem, hd_q⟩ := exists_of_mask_bool QuadCert.q 0 genL c2L hc2_cov hc_mem hb
        have hd_q' : d.q = q := hd_q.trans hc_q
        rw [← hd_q'] at hcanon ⊢
        exact checkQuadCert_sound B (Or.inl rfl) (tor_of_charP (K := K)) act d (hc2_ok d hd_mem)
          hcanon a
    · by_cases hq5 : qChar = 5
      · subst hq5
        by_cases hb : (c.mask >>> 2) % 2 = 0
        · have hmask : MaskInj V c.mask := maskInj_of_charP_avoid (K := K)
            (by omega) (by omega) (fun _ => hb) (by omega) (by omega) (by omega) (by omega)
          rw [← hc_q] at hcanon ⊢
          exact checkGenCert_sound B act c (hgen_ok c hc_mem) h3bij hmask hcanon a
        · obtain ⟨d, hd_mem, hd_q⟩ := exists_of_mask_bool QuadCert.q 2 genL c5L hc5_cov hc_mem hb
          have hd_q' : d.q = q := hd_q.trans hc_q
          rw [← hd_q'] at hcanon ⊢
          exact checkQuadCert_sound B (Or.inr rfl) (tor_of_charP (K := K)) act d (hc5_ok d hd_mem)
            hcanon a
      · by_cases hq7 : qChar = 7
        · subst hq7
          by_cases hb : (c.mask >>> 3) % 2 = 0
          · have hmask : MaskInj V c.mask := maskInj_of_charP_avoid (K := K)
              (by omega) (by omega) (by omega) (fun _ => hb) (by omega) (by omega) (by omega)
            rw [← hc_q] at hcanon ⊢
            exact checkGenCert_sound B act c (hgen_ok c hc_mem) h3bij hmask hcanon a
          · obtain ⟨d, hd_mem, hd_q⟩ := exists_of_mask_bool TripleCert.q 3 genL c7L hc7_cov hc_mem hb
            have hd_q' : d.q = q := hd_q.trans hc_q
            rw [← hd_q'] at hcanon ⊢
            exact checkTripleCert_sound B (Or.inl rfl) (tor_of_charP (K := K)) act d
              (hc7_ok d hd_mem) hcanon a
        · by_cases hq13 : qChar = 13
          · subst hq13
            by_cases hb : (c.mask >>> 4) % 2 = 0
            · have hmask : MaskInj V c.mask := maskInj_of_charP_avoid (K := K)
                (by omega) (by omega) (by omega) (by omega) (fun _ => hb) (by omega) (by omega)
              rw [← hc_q] at hcanon ⊢
              exact checkGenCert_sound B act c (hgen_ok c hc_mem) h3bij hmask hcanon a
            · obtain ⟨d, hd_mem, hd_q⟩ :=
                exists_of_mask_bool TripleCert.q 4 genL c13L hc13_cov hc_mem hb
              have hd_q' : d.q = q := hd_q.trans hc_q
              rw [← hd_q'] at hcanon ⊢
              exact checkTripleCert_sound B (Or.inr (Or.inl rfl)) (tor_of_charP (K := K)) act d
                (hc13_ok d hd_mem) hcanon a
          · by_cases hq19 : qChar = 19
            · subst hq19
              by_cases hb : (c.mask >>> 5) % 2 = 0
              · have hmask : MaskInj V c.mask := maskInj_of_charP_avoid (K := K)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hb) (by omega)
                rw [← hc_q] at hcanon ⊢
                exact checkGenCert_sound B act c (hgen_ok c hc_mem) h3bij hmask hcanon a
              · obtain ⟨d, hd_mem, hd_q⟩ :=
                  exists_of_mask_bool TripleCert.q 5 genL c19L hc19_cov hc_mem hb
                have hd_q' : d.q = q := hd_q.trans hc_q
                rw [← hd_q'] at hcanon ⊢
                exact checkTripleCert_sound B (Or.inr (Or.inr (Or.inl rfl)))
                  (tor_of_charP (K := K)) act d (hc19_ok d hd_mem) hcanon a
            · by_cases hq31 : qChar = 31
              · subst hq31
                by_cases hb : (c.mask >>> 6) % 2 = 0
                · have hmask : MaskInj V c.mask := maskInj_of_charP_avoid (K := K)
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hb)
                  rw [← hc_q] at hcanon ⊢
                  exact checkGenCert_sound B act c (hgen_ok c hc_mem) h3bij hmask hcanon a
                · obtain ⟨d, hd_mem, hd_q⟩ :=
                    exists_of_mask_bool TripleCert.q 6 genL c31L hc31_cov hc_mem hb
                  have hd_q' : d.q = q := hd_q.trans hc_q
                  rw [← hd_q'] at hcanon ⊢
                  exact checkTripleCert_sound B (Or.inr (Or.inr (Or.inr rfl)))
                    (tor_of_charP (K := K)) act d (hc31_ok d hd_mem) hcanon a
              · have hmask : MaskInj V c.mask := maskInj_of_charP_avoid (K := K)
                  (fun h => absurd h hq2) (fun h => absurd h hq3) (fun h => absurd h hq5)
                  (fun h => absurd h hq7) (fun h => absurd h hq13) (fun h => absurd h hq19)
                  (fun h => absurd h hq31)
                rw [← hc_q] at hcanon ⊢
                exact checkGenCert_sound B act c (hgen_ok c hc_mem) h3bij hmask hcanon a

/-! ## Conversion between `HasSmallDyadicCycle` and Mathlib `SimpleGraph.Walk.IsCycle` -/

/-- A simple dyadic cycle of length at most `32` has exact length in `{4, 8, 16, 32}`
and yields a Mathlib `SimpleGraph.Walk.IsCycle`. -/
theorem HasSmallDyadicCycle.exists_isCycle_32 {V : Type*} {G : SimpleGraph V}
    (h : HasSmallDyadicCycle G.Adj 32) :
    ∃ L ∈ ({4, 8, 16, 32} : Finset ℕ), ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L := by
  obtain ⟨k, hk2, hk32, hsc⟩ := h.exists_hasSimpleCycle
  have hk_le : k ≤ 5 := by
    by_contra hgt
    have h6 : 6 ≤ k := by omega
    have h64 : 64 ≤ 2 ^ k := by
      calc 64 = 2 ^ 6 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h6
    omega
  have hmem : 2 ^ k ∈ ({4, 8, 16, 32} : Finset ℕ) := by
    interval_cases k <;> decide
  exact ⟨2 ^ k, hmem, hsc.exists_isCycle⟩

/-! ## Constructors from linear maps and scalar roots of unity -/

/-- Any `K`-linear map `T : V →ₗ[K] V` satisfying `T³ = I` defines a `C₃`-action on `V`. -/
def linearAction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (hT : ∀ v : V, T (T (T v)) = v) : C3Action V where
  toFun := T.toAddMonoidHom
  cube := hT

private theorem scalarActionOfField_cube {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : K) (hω : ω ^ 3 = 1) (v : V) :
    (ω • (LinearMap.id : V →ₗ[K] V))
      ((ω • (LinearMap.id : V →ₗ[K] V))
        ((ω • (LinearMap.id : V →ₗ[K] V)) v)) = v := by
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
  have h3 : ω * (ω * ω) = 1 := by
    calc ω * (ω * ω) = ω ^ 3 := by ring
      _ = 1 := hω
  rw [h3, one_smul]

/-- Scalar multiplication by `ω ∈ K` with `ω³ = 1` defines a `K`-linear `C₃`-action on `V`. -/
def scalarActionOfField {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : K) (hω : ω ^ 3 = 1) : C3Action V :=
  linearAction (ω • (LinearMap.id : V →ₗ[K] V)) (scalarActionOfField_cube ω hω)

/-! ## Main Theorem 1: All linear `C₃` lifts of `K₃,₃` and `Q₃` (every field, every vector space) -/

/-- Every regular voltage lift of `K₃,₃` by `V ⋊_T C₃`, for any field `K`, any `K`-vector
space `V`, and any `K`-linear map `T` with `T³ = I`, has a simple cycle of length
`4`, `8`, `16`, or `32`. -/
theorem k33_linear_c3_bound {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (hT : ∀ v : V, T (T (T v)) = v)
    (α : Fin 6 → Fin 6 → SemidirectC3 (linearAction T hT))
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift K33 α hα).Adj 32 := by
  refine gauge_reduction_K33 α hα (reduce_to_canonicalQ .k33 (linearAction T hT) ?_)
  intro act' _ q hcanon a
  exact canonical_linear_dispatch .k33 (K := K)
    genK33All genK33All_ok genK33_cover_bool
    char2K33 char2K33_all_ok genK33_mask_char2_bool
    char3K33 char3K33_all_ok char3K33_cover_bool
    char5K33 char5K33_all_ok genK33_mask_char5_bool
    char7K33 char7K33_all_ok genK33_mask_char7_bool
    char13K33 char13K33_all_ok genK33_mask_char13_bool
    char19K33 char19K33_all_ok genK33_mask_char19_bool
    char31K33 char31K33_all_ok genK33_mask_char31_bool
    act' q hcanon a

/-- Every regular voltage lift of `Q₃` by `V ⋊_T C₃`, for any field `K`, any `K`-vector
space `V`, and any `K`-linear map `T` with `T³ = I`, has a simple cycle of length
`4`, `8`, `16`, or `32`. -/
theorem q3_linear_c3_bound {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (hT : ∀ v : V, T (T (T v)) = v)
    (α : Fin 8 → Fin 8 → SemidirectC3 (linearAction T hT))
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift Q3 α hα).Adj 32 := by
  refine gauge_reduction_Q3 α hα (reduce_to_canonicalQ .q3 (linearAction T hT) ?_)
  intro act' _ q hcanon a
  exact canonical_linear_dispatch .q3 (K := K)
    genQ3All genQ3All_ok genQ3_cover_bool
    char2Q3 char2Q3_all_ok genQ3_mask_char2_bool
    char3Q3All char3Q3All_ok char3Q3_cover_bool
    char5Q3 char5Q3_all_ok genQ3_mask_char5_bool
    char7Q3 char7Q3_all_ok genQ3_mask_char7_bool
    char13Q3 char13Q3_all_ok genQ3_mask_char13_bool
    char19Q3 char19Q3_all_ok genQ3_mask_char19_bool
    char31Q3 char31Q3_all_ok genQ3_mask_char31_bool
    act' q hcanon a

/-- Mathlib `SimpleGraph.Walk.IsCycle` formulation of `k33_linear_c3_bound`. -/
theorem k33_linear_c3_isCycle {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (hT : ∀ v : V, T (T (T v)) = v)
    (α : Fin 6 → Fin 6 → SemidirectC3 (linearAction T hT))
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    ∃ L ∈ ({4, 8, 16, 32} : Finset ℕ),
      ∃ (u : Fin 6 × SemidirectC3 (linearAction T hT)) (p : (voltageLift K33 α hα).Walk u u),
        p.IsCycle ∧ p.length = L :=
  (k33_linear_c3_bound T hT α hα).exists_isCycle_32

/-- Mathlib `SimpleGraph.Walk.IsCycle` formulation of `q3_linear_c3_bound`. -/
theorem q3_linear_c3_isCycle {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (hT : ∀ v : V, T (T (T v)) = v)
    (α : Fin 8 → Fin 8 → SemidirectC3 (linearAction T hT))
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    ∃ L ∈ ({4, 8, 16, 32} : Finset ℕ),
      ∃ (u : Fin 8 × SemidirectC3 (linearAction T hT)) (p : (voltageLift Q3 α hα).Walk u u),
        p.IsCycle ∧ p.length = L :=
  (q3_linear_c3_bound T hT α hα).exists_isCycle_32

/-! ## Main Theorem 2: Coprime-order abelian group extension -/

/-- General abelian group extension for `K₃,₃`: holds for any additive abelian group `A`
with `MulBij A 3` and `MulInj A p` for `p ∈ {2, 5, 7, 13, 19, 31}`. -/
theorem k33_abelian_c3_bound {A : Type*} [AddCommGroup A] (act : C3Action A)
    (h2 : MulInj A 2) (h3 : MulBij A 3) (h5 : MulInj A 5) (h7 : MulInj A 7)
    (h13 : MulInj A 13) (h19 : MulInj A 19) (h31 : MulInj A 31)
    (α : Fin 6 → Fin 6 → SemidirectC3 act)
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift K33 α hα).Adj 32 := by
  refine gauge_reduction_K33 α hα (reduce_to_canonicalQ .k33 act ?_)
  intro act' _ q hcanon a
  obtain ⟨c, hc_mem, hc_q⟩ := exists_of_cover_bool GenCert.q 4 genK33All genK33_cover_bool hcanon
  have hmask : MaskInj A c.mask :=
    ⟨fun _ => h2, fun _ => mulInj_of_mulBij h3, fun _ => h5, fun _ => h7,
     fun _ => h13, fun _ => h19, fun _ => h31⟩
  rw [← hc_q] at hcanon ⊢
  exact checkGenCert_sound .k33 act' c (genK33All_ok c hc_mem) h3 hmask hcanon a

/-- General abelian group extension for `Q₃`: holds for any additive abelian group `A`
with `MulBij A 3` and `MulInj A p` for `p ∈ {2, 5, 7, 13, 19, 31}`. -/
theorem q3_abelian_c3_bound {A : Type*} [AddCommGroup A] (act : C3Action A)
    (h2 : MulInj A 2) (h3 : MulBij A 3) (h5 : MulInj A 5) (h7 : MulInj A 7)
    (h13 : MulInj A 13) (h19 : MulInj A 19) (h31 : MulInj A 31)
    (α : Fin 8 → Fin 8 → SemidirectC3 act)
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift Q3 α hα).Adj 32 := by
  refine gauge_reduction_Q3 α hα (reduce_to_canonicalQ .q3 act ?_)
  intro act' _ q hcanon a
  obtain ⟨c, hc_mem, hc_q⟩ := exists_of_cover_bool GenCert.q 5 genQ3All genQ3_cover_bool hcanon
  have hmask : MaskInj A c.mask :=
    ⟨fun _ => h2, fun _ => mulInj_of_mulBij h3, fun _ => h5, fun _ => h7,
     fun _ => h13, fun _ => h19, fun _ => h31⟩
  rw [← hc_q] at hcanon ⊢
  exact checkGenCert_sound .q3 act' c (genQ3All_ok c hc_mem) h3 hmask hcanon a

private theorem coprime_mul_factors {n : ℕ}
    (hcop : Nat.Coprime n (2 * 3 * 5 * 7 * 13 * 19 * 31)) :
    Nat.Coprime n 2 ∧ Nat.Coprime n 3 ∧ Nat.Coprime n 5 ∧ Nat.Coprime n 7 ∧
    Nat.Coprime n 13 ∧ Nat.Coprime n 19 ∧ Nat.Coprime n 31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Nat.Coprime.coprime_dvd_right (by decide) hcop

/-- Finite abelian group extension for `K₃,₃`: any finite abelian group `A` of order
coprime to `{2, 3, 5, 7, 13, 19, 31}` and any `T` with `T³ = I`. -/
theorem k33_coprime_abelian_c3_bound {A : Type*} [AddCommGroup A] [Fintype A]
    (hcop : Nat.Coprime (Fintype.card A) (2 * 3 * 5 * 7 * 13 * 19 * 31))
    (act : C3Action A)
    (α : Fin 6 → Fin 6 → SemidirectC3 act)
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift K33 α hα).Adj 32 := by
  obtain ⟨c2, c3, c5, c7, c13, c19, c31⟩ := coprime_mul_factors hcop
  exact k33_abelian_c3_bound act
    (mulInj_of_mulBij (mulBij_of_coprime_card c2))
    (mulBij_of_coprime_card c3)
    (mulInj_of_mulBij (mulBij_of_coprime_card c5))
    (mulInj_of_mulBij (mulBij_of_coprime_card c7))
    (mulInj_of_mulBij (mulBij_of_coprime_card c13))
    (mulInj_of_mulBij (mulBij_of_coprime_card c19))
    (mulInj_of_mulBij (mulBij_of_coprime_card c31)) α hα

/-- Finite abelian group extension for `Q₃`: any finite abelian group `A` of order
coprime to `{2, 3, 5, 7, 13, 19, 31}` and any `T` with `T³ = I`. -/
theorem q3_coprime_abelian_c3_bound {A : Type*} [AddCommGroup A] [Fintype A]
    (hcop : Nat.Coprime (Fintype.card A) (2 * 3 * 5 * 7 * 13 * 19 * 31))
    (act : C3Action A)
    (α : Fin 8 → Fin 8 → SemidirectC3 act)
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift Q3 α hα).Adj 32 := by
  obtain ⟨c2, c3, c5, c7, c13, c19, c31⟩ := coprime_mul_factors hcop
  exact q3_abelian_c3_bound act
    (mulInj_of_mulBij (mulBij_of_coprime_card c2))
    (mulBij_of_coprime_card c3)
    (mulInj_of_mulBij (mulBij_of_coprime_card c5))
    (mulInj_of_mulBij (mulBij_of_coprime_card c7))
    (mulInj_of_mulBij (mulBij_of_coprime_card c13))
    (mulInj_of_mulBij (mulBij_of_coprime_card c19))
    (mulInj_of_mulBij (mulBij_of_coprime_card c31)) α hα

theorem k33_coprime_abelian_c3_isCycle {A : Type*} [AddCommGroup A] [Fintype A]
    (hcop : Nat.Coprime (Fintype.card A) (2 * 3 * 5 * 7 * 13 * 19 * 31))
    (act : C3Action A)
    (α : Fin 6 → Fin 6 → SemidirectC3 act)
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    ∃ L ∈ ({4, 8, 16, 32} : Finset ℕ),
      ∃ (u : Fin 6 × SemidirectC3 act) (p : (voltageLift K33 α hα).Walk u u),
        p.IsCycle ∧ p.length = L :=
  (k33_coprime_abelian_c3_bound hcop act α hα).exists_isCycle_32

theorem q3_coprime_abelian_c3_isCycle {A : Type*} [AddCommGroup A] [Fintype A]
    (hcop : Nat.Coprime (Fintype.card A) (2 * 3 * 5 * 7 * 13 * 19 * 31))
    (act : C3Action A)
    (α : Fin 8 → Fin 8 → SemidirectC3 act)
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    ∃ L ∈ ({4, 8, 16, 32} : Finset ℕ),
      ∃ (u : Fin 8 × SemidirectC3 act) (p : (voltageLift Q3 α hα).Walk u u),
        p.IsCycle ∧ p.length = L :=
  (q3_coprime_abelian_c3_bound hcop act α hα).exists_isCycle_32

/-! ## Corollary: Scalar-translation lifts (`V ⋊_ω C₃`, `ω³ = 1`) -/

theorem k33_scalar_translation_bound {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : K) (hω : ω ^ 3 = 1)
    (α : Fin 6 → Fin 6 → SemidirectC3 (scalarActionOfField (V := V) ω hω))
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift K33 α hα).Adj 32 :=
  k33_linear_c3_bound (ω • (LinearMap.id : V →ₗ[K] V)) (scalarActionOfField_cube ω hω) α hα

theorem q3_scalar_translation_bound {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : K) (hω : ω ^ 3 = 1)
    (α : Fin 8 → Fin 8 → SemidirectC3 (scalarActionOfField (V := V) ω hω))
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    HasSmallDyadicCycle (voltageLift Q3 α hα).Adj 32 :=
  q3_linear_c3_bound (ω • (LinearMap.id : V →ₗ[K] V)) (scalarActionOfField_cube ω hω) α hα

/-! ## Main Theorem 3: Connected sharpness at cycle length `32` -/

/-- Connected sharpness witness for `K₃,₃` (`𝔽₁₃₉ ⋊₄₂ C₃`, `2,502` vertices):
connected, has no simple cycle of length `4`, `8`, or `16`, and has a simple cycle of length `32`. -/
theorem k33_sharpness_32 :
    sharpK33Graph.Connected ∧
    (∀ L ∈ ({4, 8, 16} : Finset ℕ),
      ¬ ∃ u, ∃ p : sharpK33Graph.Walk u u, p.IsCycle ∧ p.length = L) ∧
    (∃ u, ∃ p : sharpK33Graph.Walk u u, p.IsCycle ∧ p.length = 32) := by
  refine ⟨sharpK33_connected, ?_, sharpK33_has_32.exists_isCycle⟩
  intro L hL ⟨u, p, hp, hlen⟩
  have hsc : HasSimpleCycle sharpK33Graph.Adj L := hlen ▸ hasSimpleCycle_of_isCycle hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl
  · exact sharpK33_no_4 hsc
  · exact sharpK33_no_8 hsc
  · exact sharpK33_no_16 hsc

/-- Connected sharpness witness for `Q₃` (`𝔽₁₀₃ ⋊₄₆ C₃`, `2,472` vertices):
connected, has no simple cycle of length `4`, `8`, or `16`, and has a simple cycle of length `32`. -/
theorem q3_sharpness_32 :
    sharpQ3Graph.Connected ∧
    (∀ L ∈ ({4, 8, 16} : Finset ℕ),
      ¬ ∃ u, ∃ p : sharpQ3Graph.Walk u u, p.IsCycle ∧ p.length = L) ∧
    (∃ u, ∃ p : sharpQ3Graph.Walk u u, p.IsCycle ∧ p.length = 32) := by
  refine ⟨sharpQ3_connected, ?_, sharpQ3_has_32.exists_isCycle⟩
  intro L hL ⟨u, p, hp, hlen⟩
  have hsc : HasSimpleCycle sharpQ3Graph.Adj L := hlen ▸ hasSimpleCycle_of_isCycle hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl
  · exact sharpQ3_no_4 hsc
  · exact sharpQ3_no_8 hsc
  · exact sharpQ3_no_16 hsc

end EGLinearC3
