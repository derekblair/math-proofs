import MathProofs.Sheehan.EightCutCert.ExchangeRule
import MathProofs.Sheehan.FourCutSwitching
import MathProofs.Sheehan.EightCutCert.Tables

/-!
# Graph-Parity Model Reduction to 13 Canonical `S_8`-Orbits (`EightCutCert.ModelReduction`)

Connects `Sheehan.EightCutParity.EightCutParityModel` to the pure-kernel finite tables in
`Tables.lean` and the RUP refutation checker in `RupKernel.lean`:

1. Establishes the exact bijection `equivMatch105 : Fin 105 ≃ PerfMatch 8` and proves
   `hConn i j = true ↔ PerfMatch.MatchConnected (match105 i) (match105 j)`.
2. Extracts the 8-bit GF(2) row-space coordinates `(rx, ry)` of any `(xX, xY)` with
   `x_X^T H x_Y = 1`, proving `pair8 rx ry = true` and `rx ≠ 0`.
3. Projects the parity data to the `S_8`-equivariant 448-variable predicate
   `Valid448`. The additional criterion can be a matching obstruction or the exchange rule.
4. Applies the 2-stage `S_8`-orbit collapse (`stage1_ok`, `stage2_ok`) to reduce
   `Nonempty EightCutParityModel` to `∃ o < 13, Valid448Row (orbRep o).1 (orbRep o).2`.
5. Proves `origClause_sound` and `checkOrigRange_sound`, yielding a one-line refutation
   combinator for each of the 13 orbit certificate modules `Orbit00`..`Orbit12`.
-/

namespace Sheehan
namespace EightCutCert

open Finset EightCutParity
open scoped Classical

/-! ### 1. Bijection `Fin 105 ≃ PerfMatch 8` and `hConn ↔ MatchConnected` -/

private lemma matchRow_inv_all (i : Nat) (hi : i < 105) :
    ∀ x, x < 8 → matchMate i x < 8 ∧ matchMate i x ≠ x ∧ matchMate i (matchMate i x) = x := by
  have hrow := allNat_sound 105 checkMatchRow match105_tables_ok i hi
  unfold checkMatchRow at hrow
  have hinv : allNat 8 (fun x => (get3 matchMateTbl i).get x < 8 &&
      (get3 matchMateTbl i).get x != x &&
      (get3 matchMateTbl i).get ((get3 matchMateTbl i).get x) == x) = true := by
    simp only [Bool.and_eq_true] at hrow
    exact hrow.1.1.1.1.1
  intro x hx
  have hx' := allNat_sound 8 _ hinv x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hx'
  exact ⟨hx'.1.1, hx'.1.2, hx'.2⟩

private lemma matchRow_enc (i : Nat) (hi : i < 105) :
    encodeMate (matchMate i) = i := by
  have hrow := allNat_sound 105 checkMatchRow match105_tables_ok i hi
  unfold checkMatchRow at hrow
  simp only [Bool.and_eq_true, beq_iff_eq] at hrow
  exact hrow.1.1.1.1.2

/-- The `i`-th canonical perfect matching of `Fin 8` (`i < 105`). -/
def match105 (i : Fin 105) : PerfMatch 8 where
  mate x := ⟨matchMate i.val x.val, (matchRow_inv_all i.val i.isLt x.val x.isLt).1⟩
  invol x := Fin.ext (matchRow_inv_all i.val i.isLt x.val x.isLt).2.2
  ne_self x := fun h => (matchRow_inv_all i.val i.isLt x.val x.isLt).2.1 (congrArg Fin.val h)

/-- Encode any `PerfMatch 8` to its natural index via `encodeMate`. -/
def encodePerfMatch (μ : PerfMatch 8) : Nat :=
  encodeMate (fun x => if h : x < 8 then (μ.mate ⟨x, h⟩).val else 0)

private lemma encodeMate_congr {f g : Nat → Nat} (h : ∀ x, x < 8 → f x = g x) :
    encodeMate f = encodeMate g := by
  unfold encodeMate
  have h0 : f 0 = g 0 := h 0 (by omega)
  dsimp only []
  rw [h0]
  have ha1 : (if g 0 == 1 then 2 else 1) < 8 := by split_ifs <;> omega
  rw [h _ ha1]
  have ha2 :
      (if (if g 0 == 1 then 2 else 1) != 1 && g 0 != 1 && g (if g 0 == 1 then 2 else 1) != 1 then 1
       else if (if g 0 == 1 then 2 else 1) != 2 && g 0 != 2 && g (if g 0 == 1 then 2 else 1) != 2 then 2
       else if (if g 0 == 1 then 2 else 1) != 3 && g 0 != 3 && g (if g 0 == 1 then 2 else 1) != 3 then 3
       else if (if g 0 == 1 then 2 else 1) != 4 && g 0 != 4 && g (if g 0 == 1 then 2 else 1) != 4 then 4
       else 5) < 8 := by split_ifs <;> omega
  rw [h _ ha2]

private def tripleMateVal (k0 a1 k1 a2 k2 a3 k3 x : Nat) : Nat :=
  if x == 0 then k0 else if x == k0 then 0
  else if x == a1 then k1 else if x == k1 then a1
  else if x == a2 then k2 else if x == k2 then a2
  else if x == a3 then k3 else a3

private def checkTriple (k0 k1 k2 : Nat) : Bool :=
  if k0 == 0 || k0 ≥ 8 then true
  else
    let a1 := if k0 == 1 then 2 else 1
    if k1 ≤ a1 || k1 ≥ 8 || k1 == k0 then true
    else
      let a2 :=
        if a1 != 1 && k0 != 1 && k1 != 1 then 1
        else if a1 != 2 && k0 != 2 && k1 != 2 then 2
        else if a1 != 3 && k0 != 3 && k1 != 3 then 3
        else if a1 != 4 && k0 != 4 && k1 != 4 then 4
        else 5
      if k2 ≤ a2 || k2 ≥ 8 || k2 == k0 || k2 == a1 || k2 == k1 then true
      else
        let used (x : Nat) : Bool :=
          x == 0 || x == k0 || x == a1 || x == k1 || x == a2 || x == k2
        let a3 :=
          if !used 1 then 1 else if !used 2 then 2 else if !used 3 then 3
          else if !used 4 then 4 else if !used 5 then 5 else if !used 6 then 6 else 7
        let k3 :=
          if !used 7 && a3 != 7 then 7 else if !used 6 && a3 != 6 then 6
          else if !used 5 && a3 != 5 then 5 else if !used 4 && a3 != 4 then 4
          else if !used 3 && a3 != 3 then 3 else 2
        let f := tripleMateVal k0 a1 k1 a2 k2 a3 k3
        let idx := encodeMate f
        idx < 105 && allNat 8 (fun x => matchMate idx x == f x)

private theorem all_triples_ok :
    allNat 8 (fun k0 => allNat 8 (fun k1 => allNat 8 (fun k2 => checkTriple k0 k1 k2))) = true := rfl

private lemma findA2_props (k0 a1 k1 : Nat) :
    let a2 :=
      if a1 != 1 && k0 != 1 && k1 != 1 then 1
      else if a1 != 2 && k0 != 2 && k1 != 2 then 2
      else if a1 != 3 && k0 != 3 && k1 != 3 then 3
      else if a1 != 4 && k0 != 4 && k1 != 4 then 4
      else 5
    a2 < 8 ∧ a2 ≠ 0 ∧ a2 ≠ k0 ∧ a2 ≠ a1 ∧ a2 ≠ k1 ∧
      ∀ x, x < a2 → x = 0 ∨ x = k0 ∨ x = a1 ∨ x = k1 := by
  intro a2
  have hfalse : ∀ n : Nat, (a1 != n && k0 != n && k1 != n) = false →
      n = 0 ∨ n = k0 ∨ n = a1 ∨ n = k1 := by
    intro n h
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
    rcases h with (h | h) | h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))
  cases h1 : (a1 != 1 && k0 != 1 && k1 != 1)
  · cases h2 : (a1 != 2 && k0 != 2 && k1 != 2)
    · cases h3 : (a1 != 3 && k0 != 3 && k1 != 3)
      · cases h4 : (a1 != 4 && k0 != 4 && k1 != 4)
        · exfalso
          have c1 := hfalse 1 h1; have c2 := hfalse 2 h2
          have c3 := hfalse 3 h3; have c4 := hfalse 4 h4
          omega
        · have ha2 : a2 = 4 := by simp [a2, h1, h2, h3, h4]
          simp only [Bool.and_eq_true, bne_iff_ne] at h4
          rw [ha2]; refine ⟨by omega, by omega, h4.1.2.symm, h4.1.1.symm, h4.2.symm, fun x hx => ?_⟩
          have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact hfalse 1 h1
          · exact hfalse 2 h2
          · exact hfalse 3 h3
      · have ha2 : a2 = 3 := by simp [a2, h1, h2, h3]
        simp only [Bool.and_eq_true, bne_iff_ne] at h3
        rw [ha2]; refine ⟨by omega, by omega, h3.1.2.symm, h3.1.1.symm, h3.2.symm, fun x hx => ?_⟩
        have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact hfalse 1 h1
        · exact hfalse 2 h2
    · have ha2 : a2 = 2 := by simp [a2, h1, h2]
      simp only [Bool.and_eq_true, bne_iff_ne] at h2
      rw [ha2]; refine ⟨by omega, by omega, h2.1.2.symm, h2.1.1.symm, h2.2.symm, fun x hx => ?_⟩
      have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact hfalse 1 h1
  · have ha2 : a2 = 1 := by simp [a2, h1]
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    rw [ha2]; exact ⟨by omega, by omega, h1.1.2.symm, h1.1.1.symm, h1.2.symm, fun x hx => by omega⟩

private lemma findA3K3_props (k0 a1 k1 a2 k2 : Nat)
    (hk0_lt : k0 < 8) (ha1_lt : a1 < 8) (hk1_lt : k1 < 8) (ha2_lt : a2 < 8) (hk2_lt : k2 < 8)
    (hk0_ne0 : k0 ≠ 0) (ha1_ne0 : a1 ≠ 0) (hk1_ne0 : k1 ≠ 0) (ha2_ne0 : a2 ≠ 0) (hk2_ne0 : k2 ≠ 0)
    (ha1_nek0 : a1 ≠ k0) (hk1_nek0 : k1 ≠ k0) (ha2_nek0 : a2 ≠ k0) (hk2_nek0 : k2 ≠ k0)
    (hk1_nea1 : k1 ≠ a1) (ha2_nea1 : a2 ≠ a1) (hk2_nea1 : k2 ≠ a1)
    (ha2_nek1 : a2 ≠ k1) (hk2_nek1 : k2 ≠ k1) (hk2_nea2 : k2 ≠ a2) :
    let used (x : Nat) : Bool := x == 0 || x == k0 || x == a1 || x == k1 || x == a2 || x == k2
    let a3 : Nat :=
      if !used 1 then 1 else if !used 2 then 2 else if !used 3 then 3
      else if !used 4 then 4 else if !used 5 then 5 else if !used 6 then 6 else 7
    let k3 : Nat :=
      if !used 7 && a3 != 7 then 7 else if !used 6 && a3 != 6 then 6
      else if !used 5 && a3 != 5 then 5 else if !used 4 && a3 != 4 then 4
      else if !used 3 && a3 != 3 then 3 else 2
    ∀ y : Nat, y < 8 → used y = false → y = a3 ∨ y = k3 := by
  intro used a3 k3 y hy hyu
  have hcard6 : ({0, k0, a1, k1, a2, k2} : Finset Nat).card = 6 := by
    simp [hk0_ne0.symm, ha1_ne0.symm, hk1_ne0.symm, ha2_ne0.symm, hk2_ne0.symm,
      ha1_nek0.symm, hk1_nek0.symm, ha2_nek0.symm, hk2_nek0.symm,
      hk1_nea1.symm, ha2_nea1.symm, hk2_nea1.symm,
      ha2_nek1.symm, hk2_nek1.symm, hk2_nea2.symm]
  have hcard_rem : ((Finset.range 8).filter fun z => used z = false).card = 2 := by
    have hpart : ((Finset.range 8).filter fun z => used z = false) =
        Finset.range 8 \ {0, k0, a1, k1, a2, k2} := by
      ext z
      simp only [mem_filter, mem_range, mem_sdiff, mem_insert, mem_singleton, used,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne, not_or]
      constructor
      · rintro ⟨hz, ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩; exact ⟨hz, h0, h1, h2, h3, h4, h5⟩
      · rintro ⟨hz, h0, h1, h2, h3, h4, h5⟩; exact ⟨hz, ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩
    have hsub6 : ({0, k0, a1, k1, a2, k2} : Finset Nat) ⊆ Finset.range 8 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; simp only [mem_range]
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hadd := Finset.card_sdiff_add_card_eq_card hsub6
    rw [← hpart, card_range, hcard6] at hadd; omega
  have hnotf : ∀ b : Bool, ¬((!b) = true) → b = true := by intro b; cases b <;> decide
  have h_a3_mem : a3 ∈ (Finset.range 8).filter (fun z => used z = false) := by
    dsimp only [a3]; split_ifs with u1 u2 u3 u4 u5 u6
    · simp only [Bool.not_eq_true'] at u1; exact mem_filter.mpr ⟨mem_range.mpr (by omega), u1⟩
    · simp only [Bool.not_eq_true'] at u2; exact mem_filter.mpr ⟨mem_range.mpr (by omega), u2⟩
    · simp only [Bool.not_eq_true'] at u3; exact mem_filter.mpr ⟨mem_range.mpr (by omega), u3⟩
    · simp only [Bool.not_eq_true'] at u4; exact mem_filter.mpr ⟨mem_range.mpr (by omega), u4⟩
    · simp only [Bool.not_eq_true'] at u5; exact mem_filter.mpr ⟨mem_range.mpr (by omega), u5⟩
    · simp only [Bool.not_eq_true'] at u6; exact mem_filter.mpr ⟨mem_range.mpr (by omega), u6⟩
    · have v1 := hnotf _ u1; have v2 := hnotf _ u2; have v3 := hnotf _ u3
      have v4 := hnotf _ u4; have v5 := hnotf _ u5; have v6 := hnotf _ u6
      have hy0 : y ≠ 0 := by intro h0; subst h0; simp [used] at hyu
      have hy7 : y = 7 := by
        by_contra hne7
        have : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [v1] at hyu; cases hyu
        · rw [v2] at hyu; cases hyu
        · rw [v3] at hyu; cases hyu
        · rw [v4] at hyu; cases hyu
        · rw [v5] at hyu; cases hyu
        · rw [v6] at hyu; cases hyu
      subst hy7; exact mem_filter.mpr ⟨mem_range.mpr (by omega), hyu⟩
  have h_a3_min : ∀ w, w < a3 → used w = true := by
    intro w hw
    have hw0 : used 0 = true := by simp [used]
    dsimp only [a3] at hw; split_ifs at hw with u1 u2 u3 u4 u5 u6
    · have hw' : w = 0 := by omega
      subst hw'; exact hw0
    · have v1 := hnotf _ u1
      have : w = 0 ∨ w = 1 := by omega
      rcases this with rfl | rfl <;> assumption
    · have v1 := hnotf _ u1; have v2 := hnotf _ u2
      have : w = 0 ∨ w = 1 ∨ w = 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    · have v1 := hnotf _ u1; have v2 := hnotf _ u2; have v3 := hnotf _ u3
      have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    · have v1 := hnotf _ u1; have v2 := hnotf _ u2; have v3 := hnotf _ u3; have v4 := hnotf _ u4
      have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
    · have v1 := hnotf _ u1; have v2 := hnotf _ u2; have v3 := hnotf _ u3
      have v4 := hnotf _ u4; have v5 := hnotf _ u5
      have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · have v1 := hnotf _ u1; have v2 := hnotf _ u2; have v3 := hnotf _ u3
      have v4 := hnotf _ u4; have v5 := hnotf _ u5; have v6 := hnotf _ u6
      have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h_k3_mem : k3 ∈ (Finset.range 8).filter (fun z => used z = false) ∧ k3 ≠ a3 := by
    have h_exists_other : ∃ z ∈ (Finset.range 8).filter (fun z => used z = false), z ≠ a3 := by
      by_contra hno; push Not at hno
      have hsub : ((Finset.range 8).filter (fun z => used z = false)) ⊆ {a3} :=
        fun z hz => mem_singleton.mpr (hno z hz)
      have hle := card_le_card hsub
      rw [hcard_rem, card_singleton] at hle; omega
    obtain ⟨z, hz, hzne⟩ := h_exists_other
    have hz_lt : z < 8 := (mem_range.mp (mem_filter.mp hz).1)
    have hz_u : used z = false := (mem_filter.mp hz).2
    have hz_gt : a3 < z := by
      by_contra hle
      have hlt : z < a3 := by omega
      have := h_a3_min z hlt
      rw [this] at hz_u; cases hz_u
    have ha3_ge1 : 1 ≤ a3 := by dsimp only [a3]; split_ifs <;> omega
    dsimp only [k3]; split_ifs with v7 v6 v5 v4 v3
    · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at v7
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), v7.1⟩, v7.2.symm⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at v6
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), v6.1⟩, v6.2.symm⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at v5
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), v5.1⟩, v5.2.symm⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at v4
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), v4.1⟩, v4.2.symm⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at v3
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), v3.1⟩, v3.2.symm⟩
    · have hz2 : z = 2 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, not_and] at v7 v6 v5 v4 v3
        have : z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hzne.symm (v3 hz_u)
        · exact absurd hzne.symm (v4 hz_u)
        · exact absurd hzne.symm (v5 hz_u)
        · exact absurd hzne.symm (v6 hz_u)
        · exact absurd hzne.symm (v7 hz_u)
      subst hz2; exact ⟨hz, hzne⟩
  have hpair_eq : ({a3, k3} : Finset Nat) = (Finset.range 8).filter (fun z => used z = false) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h_a3_mem
      · exact h_k3_mem.1
    · rw [hcard_rem, card_pair h_k3_mem.2.symm]
  have hy_mem : y ∈ ({a3, k3} : Finset Nat) := by
    rw [hpair_eq]; exact mem_filter.mpr ⟨mem_range.mpr hy, hyu⟩
  simpa [mem_insert, mem_singleton] using hy_mem

private lemma encodePerfMatch_spec (μ : PerfMatch 8) :
    encodePerfMatch μ < 105 ∧ ∀ x : Fin 8, matchMate (encodePerfMatch μ) x.val = (μ.mate x).val := by
  let k0 := (μ.mate 0).val
  have hk0_lt : k0 < 8 := (μ.mate 0).isLt
  have hk0_ne0 : k0 ≠ 0 := fun h => μ.ne_self 0 (Fin.ext h)
  let a1 : Nat := if k0 == 1 then 2 else 1
  have ha1_val : (k0 = 1 ∧ a1 = 2) ∨ (k0 ≠ 1 ∧ a1 = 1) := by
    by_cases h : k0 = 1
    · left; refine ⟨h, ?_⟩; dsimp [a1]; simp [h]
    · right; refine ⟨h, ?_⟩; dsimp [a1]; simp [h]
  have ha1_lt : a1 < 8 := by rcases ha1_val with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have ha1_ne0 : a1 ≠ 0 := by rcases ha1_val with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have ha1_nek0 : a1 ≠ k0 := by rcases ha1_val with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  let k1 := (μ.mate ⟨a1, ha1_lt⟩).val
  have hk1_lt : k1 < 8 := (μ.mate ⟨a1, ha1_lt⟩).isLt
  have hk1_ne0 : k1 ≠ 0 := by
    intro h; have h0 : μ.mate ⟨a1, ha1_lt⟩ = 0 := Fin.ext h
    have := congrArg μ.mate h0; rw [μ.invol] at this
    exact ha1_nek0 (congrArg Fin.val this)
  have hk1_nek0 : k1 ≠ k0 := by
    intro h; have h0 : μ.mate ⟨a1, ha1_lt⟩ = μ.mate 0 := Fin.ext h
    have := congrArg μ.mate h0; rw [μ.invol, μ.invol] at this
    exact ha1_ne0 (congrArg Fin.val this)
  have hk1_nea1 : k1 ≠ a1 := fun h => μ.ne_self ⟨a1, ha1_lt⟩ (Fin.ext h)
  have hk1_gt_a1 : a1 < k1 := by rcases ha1_val with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  let a2 : Nat :=
    if a1 != 1 && k0 != 1 && k1 != 1 then 1
    else if a1 != 2 && k0 != 2 && k1 != 2 then 2
    else if a1 != 3 && k0 != 3 && k1 != 3 then 3
    else if a1 != 4 && k0 != 4 && k1 != 4 then 4
    else 5
  obtain ⟨ha2_lt, ha2_ne0, ha2_nek0, ha2_nea1, ha2_nek1, ha2_min⟩ := findA2_props k0 a1 k1
  let k2 := (μ.mate ⟨a2, ha2_lt⟩).val
  have hk2_lt : k2 < 8 := (μ.mate ⟨a2, ha2_lt⟩).isLt
  have hk2_ne0 : k2 ≠ 0 := by
    intro h; have h0 : μ.mate ⟨a2, ha2_lt⟩ = 0 := Fin.ext h
    have := congrArg μ.mate h0; rw [μ.invol] at this
    exact ha2_nek0 (congrArg Fin.val this)
  have hk2_nek0 : k2 ≠ k0 := by
    intro h; have h0 : μ.mate ⟨a2, ha2_lt⟩ = μ.mate 0 := Fin.ext h
    have := congrArg μ.mate h0; rw [μ.invol, μ.invol] at this
    exact ha2_ne0 (congrArg Fin.val this)
  have hk2_nea1 : k2 ≠ a1 := by
    intro h; have h0 : μ.mate ⟨a2, ha2_lt⟩ = ⟨a1, ha1_lt⟩ := Fin.ext h
    have := congrArg μ.mate h0; rw [μ.invol] at this
    exact ha2_nek1 (congrArg Fin.val this)
  have hk2_nek1 : k2 ≠ k1 := by
    intro h; have h0 : μ.mate ⟨a2, ha2_lt⟩ = μ.mate ⟨a1, ha1_lt⟩ := Fin.ext h
    have := congrArg μ.mate h0; rw [μ.invol, μ.invol] at this
    exact ha2_nea1 (congrArg Fin.val this)
  have hk2_nea2 : k2 ≠ a2 := fun h => μ.ne_self ⟨a2, ha2_lt⟩ (Fin.ext h)
  have hk2_gt_a2 : a2 < k2 := by
    by_contra hle
    have hlt : k2 < a2 := by omega
    rcases ha2_min k2 hlt with h | h | h | h
    · exact hk2_ne0 h
    · exact hk2_nek0 h
    · exact hk2_nea1 h
    · exact hk2_nek1 h
  let used (x : Nat) : Bool := x == 0 || x == k0 || x == a1 || x == k1 || x == a2 || x == k2
  let a3 : Nat :=
    if !used 1 then 1 else if !used 2 then 2 else if !used 3 then 3
    else if !used 4 then 4 else if !used 5 then 5 else if !used 6 then 6 else 7
  let k3 : Nat :=
    if !used 7 && a3 != 7 then 7 else if !used 6 && a3 != 6 then 6
    else if !used 5 && a3 != 5 then 5 else if !used 4 && a3 != 4 then 4
    else if !used 3 && a3 != 3 then 3 else 2
  have h_cover : ∀ y : Nat, y < 8 → used y = false → y = a3 ∨ y = k3 :=
    findA3K3_props k0 a1 k1 a2 k2 hk0_lt ha1_lt hk1_lt ha2_lt hk2_lt
      hk0_ne0 ha1_ne0 hk1_ne0 ha2_ne0 hk2_ne0
      ha1_nek0 hk1_nek0 ha2_nek0 hk2_nek0
      hk1_nea1 ha2_nea1 hk2_nea1 ha2_nek1 hk2_nek1 hk2_nea2
  have h_a3_k3 : ∀ x : Fin 8, tripleMateVal k0 a1 k1 a2 k2 a3 k3 x.val = (μ.mate x).val := by
    have hmu_not_used : ∀ x : Fin 8, used x.val = false → used (μ.mate x).val = false := by
      intro x hx
      by_contra hnot
      have htu : used (μ.mate x).val = true := by cases hu : used (μ.mate x).val <;> simp [hu] at hnot ⊢
      dsimp only [used] at htu hx
      simp only [Bool.or_eq_true, beq_iff_eq] at htu
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
      rcases htu with (((((h | h) | h) | h) | h) | h)
      · have h' : μ.mate x = 0 := Fin.ext h
        have := congrArg μ.mate h'; rw [μ.invol] at this
        exact hx.1.1.1.1.2 (congrArg Fin.val this)
      · have h' : μ.mate x = μ.mate 0 := Fin.ext h
        have := congrArg μ.mate h'; rw [μ.invol, μ.invol] at this
        exact hx.1.1.1.1.1 (congrArg Fin.val this)
      · have h' : μ.mate x = ⟨a1, ha1_lt⟩ := Fin.ext h
        have := congrArg μ.mate h'; rw [μ.invol] at this
        exact hx.1.1.2 (congrArg Fin.val this)
      · have h' : μ.mate x = μ.mate ⟨a1, ha1_lt⟩ := Fin.ext h
        have := congrArg μ.mate h'; rw [μ.invol, μ.invol] at this
        exact hx.1.1.1.2 (congrArg Fin.val this)
      · have h' : μ.mate x = ⟨a2, ha2_lt⟩ := Fin.ext h
        have := congrArg μ.mate h'; rw [μ.invol] at this
        exact hx.2 (congrArg Fin.val this)
      · have h' : μ.mate x = μ.mate ⟨a2, ha2_lt⟩ := Fin.ext h
        have := congrArg μ.mate h'; rw [μ.invol, μ.invol] at this
        exact hx.1.2 (congrArg Fin.val this)
    intro x
    unfold tripleMateVal
    simp only [beq_iff_eq]
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte]; rw [show x = 0 from Fin.ext hx0]
    · simp only [hx0, ↓reduceIte]
      by_cases hxk0 : x.val = k0
      · simp only [hxk0, ↓reduceIte]
        have hx' : x = μ.mate 0 := Fin.ext hxk0
        rw [hx', μ.invol]; rfl
      · simp only [hxk0, ↓reduceIte]
        by_cases hxa1 : x.val = a1
        · simp only [hxa1, ↓reduceIte]
          have hx' : x = ⟨a1, ha1_lt⟩ := Fin.ext hxa1
          rw [hx']
        · simp only [hxa1, ↓reduceIte]
          by_cases hxk1 : x.val = k1
          · simp only [hxk1, ↓reduceIte]
            have hx' : x = μ.mate ⟨a1, ha1_lt⟩ := Fin.ext hxk1
            rw [hx', μ.invol]
          · simp only [hxk1, ↓reduceIte]
            by_cases hxa2 : x.val = a2
            · simp only [hxa2, ↓reduceIte]
              have hx' : x = ⟨a2, ha2_lt⟩ := Fin.ext hxa2
              rw [hx']
            · simp only [hxa2, ↓reduceIte]
              by_cases hxk2 : x.val = k2
              · simp only [hxk2, ↓reduceIte]
                have hx' : x = μ.mate ⟨a2, ha2_lt⟩ := Fin.ext hxk2
                rw [hx', μ.invol]
              · simp only [hxk2, ↓reduceIte]
                have hxu : used x.val = false := by
                  dsimp only [used]; simp [hx0, hxk0, hxa1, hxk1, hxa2, hxk2]
                have hmxu := hmu_not_used x hxu
                have hmx_in := h_cover (μ.mate x).val (μ.mate x).isLt hmxu
                have hx_in := h_cover x.val x.isLt hxu
                have hne : (μ.mate x).val ≠ x.val := fun h => μ.ne_self x (Fin.ext h)
                rcases hx_in with hxa3 | hxk3
                · simp only [hxa3, ↓reduceIte]
                  rcases hmx_in with h | h
                  · omega
                  · exact h.symm
                · by_cases hne_a3 : x.val = a3
                  · simp only [hne_a3, ↓reduceIte]
                    rcases hmx_in with h | h
                    · omega
                    · exact h.symm
                  · simp only [hne_a3, ↓reduceIte]
                    rcases hmx_in with h | h
                    · exact h.symm
                    · omega
  have htr := allNat_sound 8 _ (allNat_sound 8 _ (allNat_sound 8 _ all_triples_ok k0 hk0_lt) k1 hk1_lt) k2 hk2_lt
  unfold checkTriple at htr
  have h1 : (k0 == 0 || k0 ≥ 8) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h2 : (k1 ≤ a1 || k1 ≥ 8 || k1 == k0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h3 : (k2 ≤ a2 || k2 ≥ 8 || k2 == k0 || k2 == a1 || k2 == k1) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  rw [h1] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
  change (if (k1 ≤ a1 || k1 ≥ 8 || k1 == k0) = true then true else _) = true at htr
  rw [h2] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
  change (if (k2 ≤ a2 || k2 ≥ 8 || k2 == k0 || k2 == a1 || k2 == k1) = true then true else _) = true at htr
  rw [h3] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr
  have htr' := (Bool.and_eq_true _ _).mp htr
  have henc_eq : encodePerfMatch μ = encodeMate (tripleMateVal k0 a1 k1 a2 k2 a3 k3) := by
    unfold encodePerfMatch
    exact encodeMate_congr (fun y hy => by simp [hy, (h_a3_k3 ⟨y, hy⟩).symm])
  rw [henc_eq]
  refine ⟨of_decide_eq_true htr'.1, fun x => ?_⟩
  have hx := allNat_sound 8 _ htr'.2 x.val x.isLt
  exact (beq_iff_eq.mp hx).trans (h_a3_k3 x)

lemma encodePerfMatch_lt (μ : PerfMatch 8) : encodePerfMatch μ < 105 :=
  (encodePerfMatch_spec μ).1

lemma match105_encodePerfMatch (μ : PerfMatch 8) :
    match105 ⟨encodePerfMatch μ, encodePerfMatch_lt μ⟩ = μ := by
  apply PerfMatch.ext; funext x
  exact Fin.ext ((encodePerfMatch_spec μ).2 x)

/-- Exact equivalence `Fin 105 ≃ PerfMatch 8`. -/
def equivMatch105 : Fin 105 ≃ PerfMatch 8 where
  toFun := match105
  invFun μ := ⟨encodePerfMatch μ, encodePerfMatch_lt μ⟩
  left_inv i := Fin.ext (by
    change encodePerfMatch (match105 i) = i.val
    unfold encodePerfMatch
    rw [encodeMate_congr (g := matchMate i.val) (fun x hx => by simp [hx, match105])]
    exact matchRow_enc i.val i.isLt)
  right_inv := match105_encodePerfMatch

private lemma hConnMates_eq (m1 m2 : Oct Nat) :
    hConnMates m1 m2 =
      match m2.get (m1.get 0) with
      | 0 => false
      | v1 =>
        match m2.get (m1.get v1) with
        | 0 => false
        | v2 =>
          match m2.get (m1.get v2) with
          | 0 => false
          | v3 => m2.get (m1.get v3) == 0 := by
  cases m1; cases m2; rfl

private lemma hConnMates_iff (m1 m2 : Oct Nat) (v1 v2 v3 v4 : Nat)
    (h1 : m2.get (m1.get 0) = v1)
    (h2 : m2.get (m1.get v1) = v2)
    (h3 : m2.get (m1.get v2) = v3)
    (h4 : m2.get (m1.get v3) = v4) :
    hConnMates m1 m2 = true ↔ v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v4 = 0 := by
  rw [hConnMates_eq, h1]
  cases v1 with
  | zero => simp
  | succ n1 =>
    change (match m2.get (m1.get (n1 + 1)) with
      | 0 => false
      | v2 => match m2.get (m1.get v2) with
              | 0 => false
              | v3 => m2.get (m1.get v3) == 0) = true ↔ _
    rw [h2]
    cases v2 with
    | zero => simp
    | succ n2 =>
      change (match m2.get (m1.get (n2 + 1)) with
        | 0 => false
        | v3 => m2.get (m1.get v3) == 0) = true ↔ _
      rw [h3]
      cases v3 with
      | zero => simp
      | succ n3 =>
        change (m2.get (m1.get (n3 + 1)) == 0) = true ↔ _
        rw [h4]; simp

/-- Exact characterization of `PerfMatch.MatchConnected` on `Fin 8` via the 4-step alternating step. -/
theorem hConn_iff_matchConnected (i j : Fin 105) :
    hConn i.val j.val = true ↔ PerfMatch.MatchConnected (match105 i) (match105 j) := by
  let μ := match105 i
  let ν := match105 j
  let step : Fin 8 → Fin 8 := fun x => ν.mate (μ.mate x)
  have hstep_val : ∀ x : Fin 8, (step x).val = (get3 matchMateTbl j.val).get ((get3 matchMateTbl i.val).get x.val) :=
    fun _ => rfl
  let v1 := step 0
  let v2 := step v1
  let v3 := step v2
  let v4 := step v3
  have hhConn : hConn i.val j.val = true ↔ v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v4 = 0 := by
    unfold hConn
    rw [hConnMates_iff _ _ v1.val v2.val v3.val v4.val
      (hstep_val 0).symm (hstep_val v1).symm (hstep_val v2).symm (hstep_val v3).symm]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
  rw [hhConn]
  -- Algebraic properties of `step` and `unionGraph μ ν`
  have hstep_inj : Function.Injective step := by
    intro a b h
    have h1 := congrArg ν.mate h
    rw [ν.invol, ν.invol] at h1
    have h2 := congrArg μ.mate h1
    rw [μ.invol, μ.invol] at h2
    exact h2
  have hreach_step : ∀ x : Fin 8, (PerfMatch.unionGraph μ ν).Reachable x (step x) := by
    intro x
    have h1 : (PerfMatch.unionGraph μ ν).Adj x (μ.mate x) := Or.inl rfl
    have h2 : (PerfMatch.unionGraph μ ν).Adj (μ.mate x) (step x) := Or.inr rfl
    exact h1.reachable.trans h2.reachable
  have hreach_mu : ∀ x : Fin 8, (PerfMatch.unionGraph μ ν).Reachable x (μ.mate x) :=
    fun x => SimpleGraph.Adj.reachable (Or.inl rfl)
  constructor
  · rintro ⟨hv1, hv2, hv3, hv4⟩
    -- All 8 vertices {0, v1, v2, v3, μ 0, μ v1, μ v2, μ v3} are distinct and reachable from 0!
    have h01 : (0 : Fin 8) ≠ v1 := hv1.symm
    have h02 : (0 : Fin 8) ≠ v2 := hv2.symm
    have h03 : (0 : Fin 8) ≠ v3 := hv3.symm
    have h12 : v1 ≠ v2 := fun h => hv1 (hstep_inj h).symm
    have h13 : v1 ≠ v3 := fun h => hv2 (hstep_inj h).symm
    have h23 : v2 ≠ v3 := fun h => hv1 (hstep_inj (hstep_inj h)).symm
    -- Orbit A = {0, v1, v2, v3} and orbit B = {μ 0, μ v1, μ v2, μ v3} are disjoint!
    have hAB : ∀ x ∈ ({0, v1, v2, v3} : Finset (Fin 8)),
        μ.mate x ∉ ({0, v1, v2, v3} : Finset (Fin 8)) := by
      -- Key conjugation identity: `step (μ.mate (step y)) = μ.mate y`
      have hconj : ∀ y : Fin 8, step (μ.mate (step y)) = μ.mate y := by
        intro y; dsimp [step]; rw [μ.invol, ν.invol]
      have hm0_0 : μ.mate 0 ≠ 0 := μ.ne_self 0
      have hm0_1 : μ.mate 0 ≠ v1 := fun h => ν.ne_self (μ.mate 0) h.symm
      have hm0_2 : μ.mate 0 ≠ v2 := by
        intro h
        have h' : step (μ.mate v1) = step v1 := by rw [hconj 0, h]
        exact μ.ne_self v1 (hstep_inj h')
      have hm0_3 : μ.mate 0 ≠ v3 := by
        intro h
        have h' : (0 : Fin 8) = ν.mate 0 := by
          calc (0 : Fin 8) = v4 := hv4.symm
            _ = step v3 := rfl
            _ = ν.mate (μ.mate (μ.mate 0)) := by rw [h]
            _ = ν.mate 0 := by rw [μ.invol]
        exact ν.ne_self 0 h'.symm
      have hm1 : μ.mate v1 ∉ ({0, v1, v2, v3} : Finset (Fin 8)) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => hm0_1 (by rw [← h, μ.invol]), μ.ne_self v1, ?_, ?_⟩
        · intro h; exact ν.ne_self (μ.mate v1) h.symm
        · intro h
          have h' : step (μ.mate v2) = step v2 := by rw [hconj v1, h]
          exact μ.ne_self v2 (hstep_inj h')
      have hm2 : μ.mate v2 ∉ ({0, v1, v2, v3} : Finset (Fin 8)) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => hm0_2 (by rw [← h, μ.invol]), ?_, μ.ne_self v2, ?_⟩
        · intro h; exact hm1 (by simp [show μ.mate v1 = v2 by rw [← h, μ.invol]])
        · intro h; exact ν.ne_self (μ.mate v2) h.symm
      have hm3 : μ.mate v3 ∉ ({0, v1, v2, v3} : Finset (Fin 8)) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => hm0_3 (by rw [← h, μ.invol]), ?_, ?_, μ.ne_self v3⟩
        · intro h; exact hm1 (by simp [show μ.mate v1 = v3 by rw [← h, μ.invol]])
        · intro h; exact hm2 (by simp [show μ.mate v2 = v3 by rw [← h, μ.invol]])
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [hm0_0, hm0_1, hm0_2, hm0_3]
      · exact hm1
      · exact hm2
      · exact hm3
    let A : Finset (Fin 8) := {0, v1, v2, v3}
    let B : Finset (Fin 8) := A.image μ.mate
    have hA_card : A.card = 4 := by
      simp [A, h01, h02, h03, h12, h13, h23]
    have hB_card : B.card = 4 := by
      rw [card_image_of_injective _ (fun a b h => by
        have := congrArg μ.mate h; rwa [μ.invol, μ.invol] at this), hA_card]
    have hdisj : Disjoint A B := by
      rw [disjoint_right]
      intro y hy
      rcases mem_image.mp hy with ⟨x, hxA, rfl⟩
      exact hAB x hxA
    have hAB_univ : A ∪ B = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint hdisj, hA_card, hB_card]
      rfl
    have hreach0 : ∀ w : Fin 8, (PerfMatch.unionGraph μ ν).Reachable 0 w := by
      have hA_reach : ∀ w ∈ A, (PerfMatch.unionGraph μ ν).Reachable 0 w := by
        intro w hw
        simp only [A, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl 0
        · exact hreach_step 0
        · exact (hreach_step 0).trans (hreach_step v1)
        · exact ((hreach_step 0).trans (hreach_step v1)).trans (hreach_step v2)
      intro w
      have hw : w ∈ A ∪ B := hAB_univ ▸ mem_univ w
      rcases mem_union.mp hw with hwA | hwB
      · exact hA_reach w hwA
      · rcases mem_image.mp hwB with ⟨x, hxA, rfl⟩
        exact (hA_reach x hxA).trans (hreach_mu x)
    exact SimpleGraph.Connected.mk (fun a b => (hreach0 a).symm.trans (hreach0 b))
  · intro hconn
    -- Helper: if `step^k 0 = 0` for `k < 4`, then the alternating orbit of size ≤ 2k < 8 is closed!
    have hclosed : ∀ S : Finset (Fin 8), (0 : Fin 8) ∈ S → S.card < 8 →
        (∀ x ∈ S, μ.mate x ∈ S) → (∀ x ∈ S, ν.mate x ∈ S) → False := by
      intro S h0S hSc hmu hnu
      have hne_univ : S ≠ univ := fun h => by rw [h, card_univ, Fintype.card_fin] at hSc; omega
      obtain ⟨w, hw⟩ : ∃ w : Fin 8, w ∉ S := by
        by_contra hall; push Not at hall
        exact hne_univ (eq_univ_iff_forall.mpr hall)
      have hr : (PerfMatch.unionGraph μ ν).Reachable 0 w := hconn 0 w
      obtain ⟨p⟩ := hr
      have hstay : ∀ {a b : Fin 8} (q : (PerfMatch.unionGraph μ ν).Walk a b), a ∈ S → b ∈ S := by
        intro a b q
        induction q with
        | nil => exact id
        | cons hadj _ ih =>
          intro ha
          apply ih
          rcases hadj with h | h
          · rw [← h]; exact hmu _ ha
          · rw [← h]; exact hnu _ ha
      exact hw (hstay p h0S)
    have hv1 : v1 ≠ 0 := by
      intro h
      let S : Finset (Fin 8) := {0, μ.mate 0}
      apply hclosed S (by simp [S]) (by
        have : ({0, μ.mate 0} : Finset (Fin 8)).card ≤ 2 := card_le_two
        change ({0, μ.mate 0} : Finset (Fin 8)).card < 8; omega)
      · intro x hx; simp only [S, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (μ.invol 0)
      · intro x hx; simp only [S, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr (by have := congrArg ν.mate h; rw [ν.invol] at this; exact this.symm)
        · exact Or.inl h
    have hv2 : v2 ≠ 0 := by
      intro h
      let S : Finset (Fin 8) := {0, v1, μ.mate 0, μ.mate v1}
      have hSc : S.card < 8 := by
        have h1 : S.card ≤ 4 := by
          calc S.card ≤ ({v1, μ.mate 0, μ.mate v1} : Finset (Fin 8)).card + 1 := card_insert_le _ _
            _ ≤ ({μ.mate 0, μ.mate v1} : Finset (Fin 8)).card + 1 + 1 := by
                have := card_insert_le v1 ({μ.mate 0, μ.mate v1} : Finset (Fin 8)); omega
            _ ≤ 2 + 1 + 1 := by
                have := card_le_two (a := μ.mate 0) (b := μ.mate v1); omega
        omega
      apply hclosed S (by simp [S]) hSc
      · intro x hx; simp only [S, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl (μ.invol 0)
        · exact Or.inr (Or.inl (μ.invol v1))
      · intro x hx; simp only [S, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by have := congrArg ν.mate h; rw [ν.invol] at this; exact this.symm)))
        · exact Or.inr (Or.inr (Or.inl (by dsimp [v1, step]; rw [ν.invol])))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
    have hv3 : v3 ≠ 0 := by
      intro h
      let S : Finset (Fin 8) := {0, v1, v2, μ.mate 0, μ.mate v1, μ.mate v2}
      have hSc : S.card < 8 := by
        have h1 : S.card ≤ 6 := by
          calc S.card ≤ ({v1, v2, μ.mate 0, μ.mate v1, μ.mate v2} : Finset (Fin 8)).card + 1 := card_insert_le _ _
            _ ≤ ({v2, μ.mate 0, μ.mate v1, μ.mate v2} : Finset (Fin 8)).card + 2 := by
                have := card_insert_le v1 ({v2, μ.mate 0, μ.mate v1, μ.mate v2} : Finset (Fin 8)); omega
            _ ≤ ({μ.mate 0, μ.mate v1, μ.mate v2} : Finset (Fin 8)).card + 3 := by
                have := card_insert_le v2 ({μ.mate 0, μ.mate v1, μ.mate v2} : Finset (Fin 8)); omega
            _ ≤ ({μ.mate v1, μ.mate v2} : Finset (Fin 8)).card + 4 := by
                have := card_insert_le (μ.mate 0) ({μ.mate v1, μ.mate v2} : Finset (Fin 8)); omega
            _ ≤ 6 := by have := card_le_two (a := μ.mate v1) (b := μ.mate v2); omega
        omega
      apply hclosed S (by simp [S]) hSc
      · intro x hx; simp only [S, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inl (μ.invol 0)
        · exact Or.inr (Or.inl (μ.invol v1))
        · exact Or.inr (Or.inr (Or.inl (μ.invol v2)))
      · intro x hx; simp only [S, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by have := congrArg ν.mate h; rw [ν.invol] at this; exact this.symm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by dsimp [v1, step]; rw [ν.invol]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp [v2, step]; rw [ν.invol])))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl h
    refine ⟨hv1, hv2, hv3, ?_⟩
    -- Since `v1, v2, v3 ≠ 0`, `step` has order 4 on `0` (as `{0, v1, v2, v3}` and its `μ`-image are disjoint)
    have hconj : ∀ y : Fin 8, step (μ.mate (step y)) = μ.mate y := by
      intro y; dsimp [step]; rw [μ.invol, ν.invol]
    have h01 : (0 : Fin 8) ≠ v1 := hv1.symm
    have h02 : (0 : Fin 8) ≠ v2 := hv2.symm
    have h03 : (0 : Fin 8) ≠ v3 := hv3.symm
    have h12 : v1 ≠ v2 := fun h => hv1 (hstep_inj h).symm
    have h13 : v1 ≠ v3 := fun h => hv2 (hstep_inj h).symm
    have h23 : v2 ≠ v3 := fun h => hv1 (hstep_inj (hstep_inj h)).symm
    -- If `v4 ≠ 0`, then `v4 ∉ {0, v1, v2, v3}` (by injectivity of `step` and `hv1..hv3`),
    -- so `v4 ∈ {μ 0, μ v1, μ v2, μ v3}`, wait: let's show `v4 = 0` by checking all 4 cases!
    by_contra hv4
    have hv4_1 : v4 ≠ v1 := fun h => hv3 (hstep_inj h)
    have hv4_2 : v4 ≠ v2 := fun h => hv2 (hstep_inj (hstep_inj h))
    have hv4_3 : v4 ≠ v3 := fun h => hv1 (hstep_inj (hstep_inj (hstep_inj h)))
    -- Count: `{0, v1, v2, v3, v4}` has 5 distinct elements; its image under `μ.mate` also has 5,
    -- so `∃ a b ∈ {0, v1, v2, v3, v4}` with `μ.mate a = b`!
    let A5 : Finset (Fin 8) := {0, v1, v2, v3, v4}
    have h04 : (0 : Fin 8) ≠ v4 := fun h => hv4 h.symm
    have hA5_card : A5.card = 5 := by
      simp [A5, h01, h02, h03, h04, h12, h13, hv4_1.symm, h23, hv4_2.symm, hv4_3.symm]
    have hB5_card : (A5.image μ.mate).card = 5 := by
      rw [card_image_of_injective _ (fun a b h => by
        have := congrArg μ.mate h; rwa [μ.invol, μ.invol] at this), hA5_card]
    have hnot_disj : ¬ Disjoint A5 (A5.image μ.mate) := by
      intro hd
      have hle : (A5 ∪ A5.image μ.mate).card ≤ 8 := by
        simpa [Fintype.card_fin] using card_le_univ (A5 ∪ A5.image μ.mate)
      rw [card_union_of_disjoint hd, hA5_card, hB5_card] at hle; omega
    rw [disjoint_left] at hnot_disj; push Not at hnot_disj
    rcases hnot_disj with ⟨b, hb, hb'⟩
    rcases mem_image.mp hb' with ⟨a, ha, hab⟩
    have hno_cross_le : ∀ d p : Nat, μ.mate (step^[p] 0) ≠ step^[p + d] 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro p heq
        match d with
        | 0 => exact μ.ne_self (step^[p] 0) heq
        | 1 => exact ν.ne_self (μ.mate (step^[p] 0)) (by simpa [Function.iterate_succ_apply'] using heq.symm)
        | d' + 2 =>
          have h1 : step (μ.mate (step^[p + 1] 0)) = step (step^[p + d' + 1] 0) := by
            rw [Function.iterate_succ_apply' step p 0, hconj, heq]
            rw [show p + (d' + 2) = (p + d' + 1) + 1 by omega, Function.iterate_succ_apply']
          exact ih d' (by omega) (p + 1) (by
            have h2 := hstep_inj h1
            rwa [show p + d' + 1 = (p + 1) + d' by omega] at h2)
    have hno_cross : ∀ p q : Nat, μ.mate (step^[p] 0) ≠ step^[q] 0 := by
      intro p q heq
      by_cases hle : p ≤ q
      · exact hno_cross_le (q - p) p (by rwa [Nat.add_sub_cancel' hle])
      · have heq' : μ.mate (step^[q] 0) = step^[p] 0 := by
          have := congrArg μ.mate heq; rw [μ.invol] at this; exact this.symm
        exact hno_cross_le (p - q) q (by rwa [Nat.add_sub_cancel' (by omega)])
    have hA5_mem : ∀ z ∈ A5, ∃ p ≤ 4, z = step^[p] 0 := by
      intro z hz
      simp only [A5, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
    rcases hA5_mem a ha with ⟨p, _, rfl⟩
    rcases hA5_mem b hb with ⟨q, _, rfl⟩
    exact hno_cross p q hab

theorem hConn_symm (i j : Nat) (hi : i < 105) (hj : j < 105) :
    hConn i j = hConn j i := by
  apply Bool.eq_iff_iff.mpr
  rw [hConn_iff_matchConnected ⟨i, hi⟩ ⟨j, hj⟩, hConn_iff_matchConnected ⟨j, hj⟩ ⟨i, hi⟩]
  exact ⟨PerfMatch.matchConnected_symm, PerfMatch.matchConnected_symm⟩

/-! ### 2. Eight-dimensional GF(2) row-space extraction -/

private lemma decide_odd_succ (n : Nat) : decide (Odd (n + 1)) = !decide (Odd n) := by
  by_cases h : Odd n
  · have h1 : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr (Odd.add_odd h odd_one)
    simp [h, h1]
  · have h1 : Odd (n + 1) := Even.add_odd (Nat.not_odd_iff_even.mp h) odd_one
    simp [h, h1]

private lemma odd_card_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred fun a => P (e a)] :
    Odd (univ.filter P).card ↔ Odd (univ.filter fun a => P (e a)).card := by
  have hc : (univ.filter P).card = (univ.filter fun a => P (e a)).card := by
    refine (Finset.card_bij (fun a _ => e a) ?_ ?_ ?_).symm
    · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha
    · intro a₁ _ a₂ _ h; exact e.injective h
    · intro b hb; refine ⟨e.symm b, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢; simpa using hb
  rw [hc]

/-- XOR fold over a list of Booleans equals `decide (Odd (count true))`. -/
private def xorFin8 (f : Nat → Bool) : Bool :=
  xor (f 0) (xor (f 1) (xor (f 2) (xor (f 3) (xor (f 4) (xor (f 5) (xor (f 6) (f 7)))))))

private lemma xorFin8_xor (f g : Nat → Bool) :
    xorFin8 (fun k => xor (f k) (g k)) = xor (xorFin8 f) (xorFin8 g) := by
  have hstep : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  unfold xorFin8; dsimp only []
  rw [hstep (f 6) (g 6) (f 7) (g 7),
      hstep (f 5) (g 5), hstep (f 4) (g 4), hstep (f 3) (g 3),
      hstep (f 2) (g 2), hstep (f 1) (g 1), hstep (f 0) (g 0)]

private lemma xorFin8_swap (F : Nat → Nat → Bool) :
    xorFin8 (fun m => xorFin8 (fun k => F m k)) =
    xorFin8 (fun k => xorFin8 (fun m => F m k)) := by
  change (xorFin8 (F 0) ^^ (xorFin8 (F 1) ^^ (xorFin8 (F 2) ^^ (xorFin8 (F 3) ^^
         (xorFin8 (F 4) ^^ (xorFin8 (F 5) ^^ (xorFin8 (F 6) ^^ xorFin8 (F 7)))))))) =
         xorFin8 (fun k => F 0 k ^^ (F 1 k ^^ (F 2 k ^^ (F 3 k ^^
         (F 4 k ^^ (F 5 k ^^ (F 6 k ^^ F 7 k)))))))
  simp only [xorFin8_xor]

private lemma xorFin8_and_const (c : Bool) (f : Nat → Bool) :
    xorFin8 (fun k => c && f k) = (c && xorFin8 f) := by
  cases c
  · simp [xorFin8]
  · simp [xorFin8]

private lemma odd_filter_xor_fin8 {α : Type*} (s : Finset α) (f : α → Nat → Bool) :
    decide (Odd (s.filter fun x => xorFin8 (f x) = true).card) =
      xorFin8 (fun k => decide (Odd (s.filter fun x => f x k = true).card)) := by
  induction s using Finset.induction_on with
  | empty => simp [xorFin8]
  | insert a s ha ih =>
    have hstep : ∀ (g : α → Bool),
        decide (Odd ((insert a s).filter (fun x => g x = true)).card) =
          xor (g a) (decide (Odd (s.filter (fun x => g x = true)).card)) := by
      intro g
      cases hga : g a
      · simp [filter_insert, hga]
      · simp [filter_insert, ha, hga, decide_odd_succ]
    rw [hstep (fun x => xorFin8 (f x))]
    simp only [hstep (fun x => f x _)]
    rw [ih, xorFin8_xor]

private def pack8 (b : Nat → Bool) : Nat :=
  (if b 0 then 1 else 0) + (if b 1 then 2 else 0) +
  (if b 2 then 4 else 0) + (if b 3 then 8 else 0) +
  (if b 4 then 16 else 0) + (if b 5 then 32 else 0) +
  (if b 6 then 64 else 0) + (if b 7 then 128 else 0)

private lemma pivMask_eq_pack8 (f : Nat → Bool) :
    pivMask f = pack8 (fun k => f (piv8 k)) := rfl

private lemma bit8_pack8_aux (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h0 : a0 ≤ 1) (h1 : a1 ≤ 1) (h2 : a2 ≤ 1) (h3 : a3 ≤ 1)
    (h4 : a4 ≤ 1) (h5 : a5 ≤ 1) (h6 : a6 ≤ 1) (h7 : a7 ≤ 1) :
    let r := a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7
    r < 256 ∧
    bit8 r 0 = (a0 == 1) ∧ bit8 r 1 = (a1 == 1) ∧ bit8 r 2 = (a2 == 1) ∧ bit8 r 3 = (a3 == 1) ∧
    bit8 r 4 = (a4 == 1) ∧ bit8 r 5 = (a5 == 1) ∧ bit8 r 6 = (a6 == 1) ∧ bit8 r 7 = (a7 == 1) := by
  intro r
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bit8; rw [show r % 2 = a0 by omega]; rfl
  · unfold bit8; rw [show (r / 2) % 2 = a1 by omega]; rfl
  · unfold bit8; rw [show (r / 4) % 2 = a2 by omega]; rfl
  · unfold bit8; rw [show (r / 8) % 2 = a3 by omega]; rfl
  · unfold bit8; rw [show (r / 16) % 2 = a4 by omega]; rfl
  · unfold bit8; rw [show (r / 32) % 2 = a5 by omega]; rfl
  · unfold bit8; rw [show (r / 64) % 2 = a6 by omega]; rfl
  · unfold bit8; rw [show (r / 128) % 2 = a7 by omega]; rfl

private lemma bit8_pack8 (b : Nat → Bool) :
    pack8 b < 256 ∧ ∀ k, k < 8 → bit8 (pack8 b) k = b k := by
  unfold pack8
  have hbound : ∀ (c : Bool), (if c then (1 : Nat) else 0) ≤ 1 := fun c => by cases c <;> decide
  have hmul : ∀ (c : Bool) (n : Nat), (if c then n else 0) = n * (if c then 1 else 0) :=
    fun c n => by cases c <;> simp
  have hbeq : ∀ (c : Bool), ((if c then (1 : Nat) else 0) == 1) = c := fun c => by cases c <;> rfl
  rw [hmul (b 1) 2, hmul (b 2) 4, hmul (b 3) 8, hmul (b 4) 16, hmul (b 5) 32, hmul (b 6) 64, hmul (b 7) 128]
  obtain ⟨hlt, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
    bit8_pack8_aux _ _ _ _ _ _ _ _
      (hbound (b 0)) (hbound (b 1)) (hbound (b 2)) (hbound (b 3))
      (hbound (b 4)) (hbound (b 5)) (hbound (b 6)) (hbound (b 7))
  refine ⟨hlt, fun k hk => ?_⟩
  match k with
  | 0 => rw [hb0, hbeq]
  | 1 => rw [hb1, hbeq]
  | 2 => rw [hb2, hbeq]
  | 3 => rw [hb3, hbeq]
  | 4 => rw [hb4, hbeq]
  | 5 => rw [hb5, hbeq]
  | 6 => rw [hb6, hbeq]
  | 7 => rw [hb7, hbeq]
  | _ + 8 => omega

/-- Pack the 8 GF(2) pivot coordinates of `x : PerfMatch 8 → Bool` into `r < 256`. -/
def packCoords (x : PerfMatch 8 → Bool) : Nat :=
  pack8 (fun k =>
    decide (Odd (univ.filter fun i : Fin 105 =>
      x (match105 i) = true ∧ bit8 (coeff105 i.val) k = true).card))

lemma packCoords_lt (x : PerfMatch 8 → Bool) : packCoords x < 256 :=
  (bit8_pack8 _).1

lemma packCoords_bit (x : PerfMatch 8 → Bool) {k : Nat} (hk : k < 8) :
    bit8 (packCoords x) k =
      decide (Odd (univ.filter fun i : Fin 105 =>
        x (match105 i) = true ∧ bit8 (coeff105 i.val) k = true).card) :=
  (bit8_pack8 _).2 k hk

/-- Profile equality: for every `x : PerfMatch 8 → Bool` and every `j : Fin 105`,
`(H x)[j] = rowBit (packCoords x) j`. -/
theorem profile_eq_rowBit (x : PerfMatch 8 → Bool) (j : Fin 105) :
    decide (Odd (univ.filter fun μ : PerfMatch 8 =>
      PerfMatch.MatchConnected μ (match105 j) ∧ x μ = true).card) =
    rowBit (packCoords x) j.val := by
  have h1 : decide (Odd (univ.filter fun μ : PerfMatch 8 =>
      PerfMatch.MatchConnected μ (match105 j) ∧ x μ = true).card) =
    decide (Odd (univ.filter fun i : Fin 105 =>
      hConn i.val j.val = true ∧ x (match105 i) = true).card) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [odd_card_equiv equivMatch105 (fun μ => PerfMatch.MatchConnected μ (match105 j) ∧ x μ = true)]
    have heq : (univ.filter fun i : Fin 105 =>
        PerfMatch.MatchConnected (equivMatch105 i) (match105 j) ∧ x (equivMatch105 i) = true) =
      (univ.filter fun i : Fin 105 =>
        hConn i.val j.val = true ∧ x (match105 i) = true) := by
      ext i; simp only [mem_filter, mem_univ, true_and]
      change (PerfMatch.MatchConnected (match105 i) (match105 j) ∧ x (match105 i) = true) ↔ _
      rw [hConn_iff_matchConnected]
    rw [← heq]
  rw [h1]
  have h2 : (univ.filter fun i : Fin 105 => hConn i.val j.val = true ∧ x (match105 i) = true) =
      (univ.filter fun i : Fin 105 =>
        xorFin8 (fun k => (x (match105 i) && bit8 (coeff105 i.val) k) && pivRow k j.val) = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [hConn_eq_rowBit i.val j.val i.isLt j.isLt]
    cases hx : x (match105 i)
    · simp [xorFin8]
    · simp [rowBit, xorFin8]
  rw [h2, odd_filter_xor_fin8]
  unfold rowBit xorFin8
  have hterm : ∀ k, k < 8 →
      decide (Odd (univ.filter fun i : Fin 105 =>
        ((x (match105 i) && bit8 (coeff105 i.val) k) && pivRow k j.val) = true).card) =
      (bit8 (packCoords x) k && pivRow k j.val) := by
    intro k hk
    rw [packCoords_bit x hk]
    cases hp : pivRow k j.val
    · simp
    · simp
  dsimp only []
  rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
      hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

/-- Bilinear pairing equality: `x_X^T H x_Y = pair8 (packCoords xX) (packCoords xY)`. -/
theorem pairing_eq_pair8 (xX xY : PerfMatch 8 → Bool) :
    decide (Odd (univ.filter fun q : PerfMatch 8 × PerfMatch 8 =>
      PerfMatch.MatchConnected q.1 q.2 ∧ xX q.1 = true ∧ xY q.2 = true).card) =
    pair8 (packCoords xX) (packCoords xY) := by
  -- Express as `∑_{i : Fin 105} (xX i && (H xY)[i]) mod 2`
  have hcard : (univ.filter fun q : PerfMatch 8 × PerfMatch 8 =>
      PerfMatch.MatchConnected q.1 q.2 ∧ xX q.1 = true ∧ xY q.2 = true).card =
    ∑ i : Fin 105,
      if xX (match105 i) = true then
        (univ.filter fun ν : PerfMatch 8 =>
          PerfMatch.MatchConnected (match105 i) ν ∧ xY ν = true).card
      else 0 := by
    have hbij : (univ.filter fun q : PerfMatch 8 × PerfMatch 8 =>
        PerfMatch.MatchConnected q.1 q.2 ∧ xX q.1 = true ∧ xY q.2 = true).card =
      (univ.filter fun q : Fin 105 × PerfMatch 8 =>
        PerfMatch.MatchConnected (match105 q.1) q.2 ∧ xX (match105 q.1) = true ∧ xY q.2 = true).card := by
      refine (Finset.card_bij (fun (q : Fin 105 × PerfMatch 8) _ => (match105 q.1, q.2)) ?_ ?_ ?_).symm
      · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq
      · intro q1 _ q2 _ h
        have ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (equivMatch105.injective h1) h2
      · intro q hq
        refine ⟨(equivMatch105.symm q.1, q.2), ?_,
          Prod.ext (equivMatch105.apply_symm_apply q.1) rfl⟩
        simp only [mem_filter, mem_univ, true_and] at hq ⊢
        rwa [show match105 (equivMatch105.symm q.1) = q.1 from equivMatch105.apply_symm_apply q.1]
    rw [hbij]
    rw [show (univ : Finset (Fin 105 × PerfMatch 8)) = univ ×ˢ univ from rfl]
    rw [card_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : xX (match105 i) = true
    · simp only [hx, ↓reduceIte, true_and, card_filter]
    · simp [hx]
  have hodd_sum : ∀ (s : Finset (Fin 105)) (f : Fin 105 → ℕ),
      decide (Odd (∑ i ∈ s, f i)) = decide (Odd (s.filter fun i => Odd (f i)).card) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, filter_insert]
      by_cases hfa : Odd (f a)
      · simp only [hfa, ↓reduceIte, card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
        have := ih
        cases h1 : decide (Odd (∑ i ∈ s, f i)) <;> rw [h1] at this
        · have hev : Even (∑ i ∈ s, f i) := Nat.not_odd_iff_even.mp (by simpa using h1)
          have hsc : Even (s.filter fun i => Odd (f i)).card := Nat.not_odd_iff_even.mp (by simpa using this.symm)
          simp [Odd.add_even hfa hev, Even.add_odd hsc odd_one]
        · have hod : Odd (∑ i ∈ s, f i) := by simpa using h1
          have hsc : Odd (s.filter fun i => Odd (f i)).card := by simpa using this.symm
          have hno1 : ¬ Odd (f a + ∑ i ∈ s, f i) := Nat.not_odd_iff_even.mpr (Odd.add_odd hfa hod)
          have hno2 : ¬ Odd ((s.filter fun i => Odd (f i)).card + 1) :=
            Nat.not_odd_iff_even.mpr (Odd.add_odd hsc odd_one)
          simp [hno1, hno2]
      · simp only [hfa, ↓reduceIte]
        have hev : Even (f a) := Nat.not_odd_iff_even.mp hfa
        rw [← ih]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro h; exact Nat.not_even_iff_odd.mp (fun hev' => hfa ((Nat.odd_add.mp h).mpr hev'))
        · intro h; exact Even.add_odd hev h
  rw [hcard, hodd_sum]
  -- Simplify each summand parity to `xX i && rowBit (packCoords xY) i`
  have hfilt : (univ.filter fun i : Fin 105 =>
      Odd (if xX (match105 i) = true then
        (univ.filter fun ν : PerfMatch 8 =>
          PerfMatch.MatchConnected (match105 i) ν ∧ xY ν = true).card
      else 0)) =
    (univ.filter fun i : Fin 105 =>
      xorFin8 (fun k => (xX (match105 i) && bit8 (coeff105 i.val) k) &&
        rowBit (packCoords xY) (piv8 k)) = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    -- Show `rowBit ry i = reconFromPivs (rowBit ry) i` for any `ry < 256`
    have hrecon_ry : rowBit (packCoords xY) i.val =
        xorFin8 (fun k => bit8 (coeff105 i.val) k && rowBit (packCoords xY) (piv8 k)) := by
      have hpiv : ∀ m, m < 8 → pivRow m i.val =
          xorFin8 (fun k => bit8 (coeff105 i.val) k && pivRow m (piv8 k)) := by
        intro m hm
        have h := allNat_sound 105 _ (allNat_sound 8 _ pivRow_recon_ok m hm) i.val i.isLt
        simpa [reconFromPivs, xorFin8] using h
      unfold rowBit
      rw [hpiv 0 (by omega), hpiv 1 (by omega), hpiv 2 (by omega), hpiv 3 (by omega),
          hpiv 4 (by omega), hpiv 5 (by omega), hpiv 6 (by omega), hpiv 7 (by omega)]
      simp only [← xorFin8_and_const, ← xorFin8_xor]
      congr 1; funext k
      cases bit8 (coeff105 i.val) k <;> simp
    cases hx : xX (match105 i)
    · simp [xorFin8]
    · simp only [↓reduceIte, Bool.true_and]
      have hsym : (univ.filter fun ν : PerfMatch 8 =>
          PerfMatch.MatchConnected (match105 i) ν ∧ xY ν = true) =
        (univ.filter fun ν : PerfMatch 8 =>
          PerfMatch.MatchConnected ν (match105 i) ∧ xY ν = true) := by
        ext ν; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨PerfMatch.matchConnected_symm h1, h2⟩,
               fun ⟨h1, h2⟩ => ⟨PerfMatch.matchConnected_symm h1, h2⟩⟩
      rw [hsym, ← hrecon_ry, ← profile_eq_rowBit xY i, decide_eq_true_eq]
  rw [hfilt, odd_filter_xor_fin8]
  unfold pair8 xorFin8
  have hterm : ∀ k, k < 8 →
      decide (Odd (univ.filter fun i : Fin 105 =>
        ((xX (match105 i) && bit8 (coeff105 i.val) k) && rowBit (packCoords xY) (piv8 k)) = true).card) =
      (bit8 (packCoords xX) k && rowBit (packCoords xY) (piv8 k)) := by
    intro k hk
    rw [packCoords_bit xX hk]
    cases hr : rowBit (packCoords xY) (piv8 k)
    · simp
    · simp
  dsimp only []
  rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
      hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

/-! ### 3. `S_8`-equivariant 448-variable semantic model (`Valid448`) -/

private lemma block70_strict (b : Nat) (hb : b < 70) :
    (block70 b).1 < (block70 b).2.1 ∧ (block70 b).2.1 < (block70 b).2.2.1 ∧
    (block70 b).2.2.1 < (block70 b).2.2.2 ∧ (block70 b).2.2.2 < 8 := by
  have h := allNat_sound 70 _ block70_strict_ok b hb
  rcases hb70 : block70 b with ⟨a, c, d, e⟩
  rw [hb70] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private lemma pair28_strict (e : Nat) (he : e < 28) :
    (pair28 e).1 < (pair28 e).2 ∧ (pair28 e).2 < 8 := by
  have h := allNat_sound 28 _ pair28_strict_ok e he
  rcases hp : pair28 e with ⟨a, b⟩
  rw [hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- The 2-edge set of matching `t < 3` on block `b < 70` as unordered pairs in `Sym2 (Fin 8)`. -/
def blockMatchEdges (b t : Nat) (hb : b < 70) : Sym2 (Fin 8) × Sym2 (Fin 8) :=
  have hlt := block70_strict b hb
  let fa : Fin 8 := ⟨(block70 b).1, by omega⟩
  let fc : Fin 8 := ⟨(block70 b).2.1, by omega⟩
  let fd : Fin 8 := ⟨(block70 b).2.2.1, by omega⟩
  let fe : Fin 8 := ⟨(block70 b).2.2.2, by omega⟩
  match t with
  | 0 => (s(fa, fc), s(fd, fe))
  | 1 => (s(fa, fd), s(fc, fe))
  | _ => (s(fa, fe), s(fc, fd))

/-- The canonical embedding `Fin 4 ↪ Fin 8` of block `b < 70`. -/
def blockEmb (b : Nat) (hb : b < 70) : Fin 4 ↪ Fin 8 where
  toFun k :=
    have hlt := block70_strict b hb
    match k with
    | ⟨0, _⟩ => ⟨(block70 b).1, by omega⟩
    | ⟨1, _⟩ => ⟨(block70 b).2.1, by omega⟩
    | ⟨2, _⟩ => ⟨(block70 b).2.2.1, by omega⟩
    | ⟨3, _⟩ => ⟨(block70 b).2.2.2, by omega⟩
  inj' := by
    have h := block70_strict b hb
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff] <;> omega

/-- The `t`-th matching on `Fin 4` (`0 ↦ matchI`, `1 ↦ matchII`, `2 ↦ matchIII`). -/
def fin4Match (t : Nat) : PerfMatch 4 :=
  match t with
  | 0 => FourCut.matchI
  | 1 => FourCut.matchII
  | _ => FourCut.matchIII

/-- Pair `e < 28` as an unordered pair in `Sym2 (Fin 8)`. -/
def pair28Sym2 (e : Nat) (he : e < 28) : Sym2 (Fin 8) :=
  have hlt := pair28_strict e he
  s(⟨(pair28 e).1, by omega⟩, ⟨(pair28 e).2, by omega⟩)

/-- `S_8`-equivariant semantic model of the pure-448 constraints for profile functions `AX, AY`.
Because `u`, `twoCovX`, `twoCovY` are indexed directly by `Sym2 (Fin 8)` and `Fin 4 ↪ Fin 8`,
transporting along any permutation `σ : Equiv.Perm (Fin 8)` is completely trivial. -/
structure Valid448 (AX AY : PerfMatch 8 → Bool) (kind : Criterion := .support) where
  u : Sym2 (Fin 8) → Bool
  twoCovX : (Fin 4 ↪ Fin 8) → PerfMatch 4 → Bool
  twoCovY : (Fin 4 ↪ Fin 8) → PerfMatch 4 → Bool
  extra : kind.Holds AX AY u twoCovX twoCovY
  htwoCov_excl : ∀ (ι : Fin 4 ↪ Fin 8) (μX μY : PerfMatch 4),
    μX ≠ μY → twoCovX ι μX = true → twoCovY ι μY = false
  -- Split-parity consequences on X: whenever `AX M = true`, for any 4 distinct edges `e0,e1,e2,e3` of `M`,
  -- there exist `s0, s1, s2, s3` with even XOR sum, `s_i → u e_i = true`, and
  -- `!(s_i ^^ s_j) →` both sides of the `{e_i, e_j}` split have an avoiding `twoCovX`.
  hsideX : ∀ (M : PerfMatch 8) {e0 e1 e2 e3 : Sym2 (Fin 8)},
    AX M = true →
    e0 ∈ M.pairs → e1 ∈ M.pairs → e2 ∈ M.pairs → e3 ∈ M.pairs →
    e0 ≠ e1 → e0 ≠ e2 → e0 ≠ e3 → e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
    ∃ s0 s1 s2 s3 : Bool,
      xor s0 (xor s1 (xor s2 s3)) = false ∧
      (s0 = true → u e0 = true) ∧ (s1 = true → u e1 = true) ∧
      (s2 = true → u e2 = true) ∧ (s3 = true → u e3 = true) ∧
      (∀ (ea eb : Sym2 (Fin 8)) (sa sb : Bool) (ι : Fin 4 ↪ Fin 8) (M_L : PerfMatch 4),
        ((ea = e0 ∧ sa = s0 ∨ ea = e1 ∧ sa = s1 ∨ ea = e2 ∧ sa = s2 ∨ ea = e3 ∧ sa = s3) ∧
         (eb = e0 ∧ sb = s0 ∨ eb = e1 ∧ sb = s1 ∨ eb = e2 ∧ sb = s2 ∨ eb = e3 ∧ sb = s3)) →
        ea ≠ eb →
        xor sa sb = false →
        (∀ k : Fin 4, M.mate (ι k) = ι (M_L.mate k)) →
        M_L.pairs.image (Sym2.map ι) = {ea, eb} →
        ∃ μ : PerfMatch 4, μ ≠ M_L ∧ twoCovX ι μ = true)
  hsideY : ∀ (M : PerfMatch 8) {e0 e1 e2 e3 : Sym2 (Fin 8)},
    AY M = true →
    e0 ∈ M.pairs → e1 ∈ M.pairs → e2 ∈ M.pairs → e3 ∈ M.pairs →
    e0 ≠ e1 → e0 ≠ e2 → e0 ≠ e3 → e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 →
    ∃ s0 s1 s2 s3 : Bool,
      xor s0 (xor s1 (xor s2 s3)) = false ∧
      (s0 = true → u e0 = false) ∧ (s1 = true → u e1 = false) ∧
      (s2 = true → u e2 = false) ∧ (s3 = true → u e3 = false) ∧
      (∀ (ea eb : Sym2 (Fin 8)) (sa sb : Bool) (ι : Fin 4 ↪ Fin 8) (M_L : PerfMatch 4),
        ((ea = e0 ∧ sa = s0 ∨ ea = e1 ∧ sa = s1 ∨ ea = e2 ∧ sa = s2 ∨ ea = e3 ∧ sa = s3) ∧
         (eb = e0 ∧ sb = s0 ∨ eb = e1 ∧ sb = s1 ∨ eb = e2 ∧ sb = s2 ∨ eb = e3 ∧ sb = s3)) →
        ea ≠ eb →
        xor sa sb = false →
        (∀ k : Fin 4, M.mate (ι k) = ι (M_L.mate k)) →
        M_L.pairs.image (Sym2.map ι) = {ea, eb} →
        ∃ μ : PerfMatch 4, μ ≠ M_L ∧ twoCovY ι μ = true)

/-- Transport `Valid448` along any permutation `σ : Equiv.Perm (Fin 8)`. -/
def Valid448.permute {AX AY : PerfMatch 8 → Bool} {kind : Criterion}
    (v : Valid448 AX AY kind) (σ : Equiv.Perm (Fin 8)) :
    Valid448 (fun M => AX (M.permute σ.symm)) (fun M => AY (M.permute σ.symm)) kind where
  u e := v.u (Sym2.map σ.symm e)
  twoCovX ι μ := v.twoCovX (ι.trans σ.symm.toEmbedding) μ
  twoCovY ι μ := v.twoCovY (ι.trans σ.symm.toEmbedding) μ
  extra := v.extra.permute σ
  htwoCov_excl ι μX μY hne hX := v.htwoCov_excl (ι.trans σ.symm.toEmbedding) μX μY hne hX
  hsideX M e0 e1 e2 e3 hAX h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 := by
    have hmem : ∀ {e}, e ∈ M.pairs → Sym2.map σ.symm e ∈ (M.permute σ.symm).pairs := by
      intro e he
      unfold PerfMatch.pairs at he ⊢
      rcases mem_image.mp he with ⟨x, _, rfl⟩
      refine mem_image.mpr ⟨σ.symm x, mem_univ _, ?_⟩
      simp [PerfMatch.permute]
    have hinj : Function.Injective (Sym2.map σ.symm) := Sym2.map.injective σ.symm.injective
    obtain ⟨s0, s1, s2, s3, hsum, hu0, hu1, hu2, hu3, hcov⟩ :=
      v.hsideX (M.permute σ.symm) hAX (hmem h0) (hmem h1) (hmem h2) (hmem h3)
        (fun h => h01 (hinj h)) (fun h => h02 (hinj h)) (fun h => h03 (hinj h))
        (fun h => h12 (hinj h)) (fun h => h13 (hinj h)) (fun h => h23 (hinj h))
    refine ⟨s0, s1, s2, s3, hsum, hu0, hu1, hu2, hu3, ?_⟩
    intro ea eb sa sb ι M_L ⟨hea, heb⟩ hne hsab hmate himg
    apply hcov (Sym2.map σ.symm ea) (Sym2.map σ.symm eb) sa sb
      (ι.trans σ.symm.toEmbedding) M_L
    · refine ⟨?_, ?_⟩
      · rcases hea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact fun h => hne (hinj h)
    · exact hsab
    · intro k; simp [PerfMatch.permute, hmate k]
    · have : (M_L.pairs.image (Sym2.map (ι.trans σ.symm.toEmbedding))) =
          (M_L.pairs.image (Sym2.map ι)).image (Sym2.map σ.symm) := by
        ext e; simp [Sym2.map_map]
      rw [this, himg]; simp
  hsideY M e0 e1 e2 e3 hAY h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 := by
    have hmem : ∀ {e}, e ∈ M.pairs → Sym2.map σ.symm e ∈ (M.permute σ.symm).pairs := by
      intro e he
      unfold PerfMatch.pairs at he ⊢
      rcases mem_image.mp he with ⟨x, _, rfl⟩
      refine mem_image.mpr ⟨σ.symm x, mem_univ _, ?_⟩
      simp [PerfMatch.permute]
    have hinj : Function.Injective (Sym2.map σ.symm) := Sym2.map.injective σ.symm.injective
    obtain ⟨s0, s1, s2, s3, hsum, hu0, hu1, hu2, hu3, hcov⟩ :=
      v.hsideY (M.permute σ.symm) hAY (hmem h0) (hmem h1) (hmem h2) (hmem h3)
        (fun h => h01 (hinj h)) (fun h => h02 (hinj h)) (fun h => h03 (hinj h))
        (fun h => h12 (hinj h)) (fun h => h13 (hinj h)) (fun h => h23 (hinj h))
    refine ⟨s0, s1, s2, s3, hsum, hu0, hu1, hu2, hu3, ?_⟩
    intro ea eb sa sb ι M_L ⟨hea, heb⟩ hne hsab hmate himg
    apply hcov (Sym2.map σ.symm ea) (Sym2.map σ.symm eb) sa sb
      (ι.trans σ.symm.toEmbedding) M_L
    · refine ⟨?_, ?_⟩
      · rcases hea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact fun h => hne (hinj h)
    · exact hsab
    · intro k; simp [PerfMatch.permute, hmate k]
    · have : (M_L.pairs.image (Sym2.map (ι.trans σ.symm.toEmbedding))) =
          (M_L.pairs.image (Sym2.map ι)).image (Sym2.map σ.symm) := by
        ext e; simp [Sym2.map_map]
      rw [this, himg]; simp

/-- The permission bit is false exactly for right-hand singleton support. -/
def Admissible (m : EightCutParityData) (kind : Criterion) : Prop :=
  kind.Holds (fun M => rowBit (packCoords m.xX) (equivMatch105.symm M).val)
    (fun M => rowBit (packCoords m.xY) (equivMatch105.symm M).val)
    (fun e => !(decide (e ∈ m.supY))) m.twoCovX m.twoCovY

theorem support_admissible (m : EightCutParityModel) : Admissible m.toEightCutParityData .support := by
  intro M
  by_contra hall
  push Not at hall
  apply m.hY_no_pm
  refine ⟨M, fun e he => ?_⟩
  by_contra hnot
  exact hall e he (by simp [hnot])

/-- Project either version of the parity data to 448 variables. -/
def ofParityData (m : EightCutParityData) {kind : Criterion} (hk : Admissible m kind) :
    Valid448 (fun M => rowBit (packCoords m.xX) (equivMatch105.symm M).val)
             (fun M => rowBit (packCoords m.xY) (equivMatch105.symm M).val) kind where
  u e := !(decide (e ∈ m.supY))
  twoCovX := m.twoCovX
  twoCovY := m.twoCovY
  extra := hk
  htwoCov_excl := m.htwoCov_excl
  hsideX M e0 e1 e2 e3 hAX h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 := by
    have hA_eq : decide (Odd (univ.filter fun μ : PerfMatch 8 =>
        PerfMatch.MatchConnected μ M ∧ m.xX μ = true).card) = true := by
      have h := profile_eq_rowBit m.xX (equivMatch105.symm M)
      rw [show match105 (equivMatch105.symm M) = M from equivMatch105.apply_symm_apply M] at h
      rw [h]; exact hAX
    refine ⟨m.sX M e0, m.sX M e1, m.sX M e2, m.sX M e3,
      m.hsplitX_sum M h0 h1 h2 h3 h01 h02 h03 h12 h13 h23,
      fun hs => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact Finset.disjoint_left.mp m.hsup_disj (m.hsX_imp M e0 hs),
      fun hs => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact Finset.disjoint_left.mp m.hsup_disj (m.hsX_imp M e1 hs),
      fun hs => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact Finset.disjoint_left.mp m.hsup_disj (m.hsX_imp M e2 hs),
      fun hs => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact Finset.disjoint_left.mp m.hsup_disj (m.hsX_imp M e3 hs),
      ?_⟩
    intro ea eb sa sb ι M_L ⟨hea, heb⟩ hne hsab hmate himg
    have hpa : ea ∈ M.pairs ∧ sa = m.sX M ea := by
      rcases hea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, rfl⟩
    have hpb : eb ∈ M.pairs ∧ sb = m.sX M eb := by
      rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, rfl⟩
    have hpair := m.hsplitX_pair M hpa.1 hpb.1 hne
    rw [hA_eq, ← hpa.2, ← hpb.2] at hpair
    have hy : m.yX M ea eb = true := by
      cases hs1 : sa <;> cases hs2 : sb <;> cases hy' : m.yX M ea eb <;>
        simp [hs1, hs2, hy'] at hsab hpair ⊢
    exact m.hyX_imp M ea eb ι M_L hy hmate himg
  hsideY M e0 e1 e2 e3 hAY h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 := by
    have hA_eq : decide (Odd (univ.filter fun ν : PerfMatch 8 =>
        PerfMatch.MatchConnected ν M ∧ m.xY ν = true).card) = true := by
      have h := profile_eq_rowBit m.xY (equivMatch105.symm M)
      rw [show match105 (equivMatch105.symm M) = M from equivMatch105.apply_symm_apply M] at h
      rw [h]; exact hAY
    refine ⟨m.sY M e0, m.sY M e1, m.sY M e2, m.sY M e3,
      m.hsplitY_sum M h0 h1 h2 h3 h01 h02 h03 h12 h13 h23,
      fun hs => by simp [m.hsY_imp M e0 hs],
      fun hs => by simp [m.hsY_imp M e1 hs],
      fun hs => by simp [m.hsY_imp M e2 hs],
      fun hs => by simp [m.hsY_imp M e3 hs],
      ?_⟩
    intro ea eb sa sb ι M_L ⟨hea, heb⟩ hne hsab hmate himg
    have hpa : ea ∈ M.pairs ∧ sa = m.sY M ea := by
      rcases hea with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, rfl⟩
    have hpb : eb ∈ M.pairs ∧ sb = m.sY M eb := by
      rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, rfl⟩
    have hpair := m.hsplitY_pair M hpa.1 hpb.1 hne
    rw [hA_eq, ← hpa.2, ← hpb.2] at hpair
    have hy : m.yY M ea eb = true := by
      cases hs1 : sa <;> cases hs2 : sb <;> cases hy' : m.yY M ea eb <;>
        simp [hs1, hs2, hy'] at hsab hpair ⊢
    exact m.hyY_imp M ea eb ι M_L hy hmate himg

/-- The matching obstruction specialization. -/
def ofParityModel (m : EightCutParityModel) :=
  ofParityData m.toEightCutParityData (support_admissible m)

/-! ### 4. Two-stage `S_8`-orbit collapse into the 13 canonical orbits -/

/-- Convert a verified `(p, q)` pair (`isBijective8Pair p q = true`) to `Equiv.Perm (Fin 8)`. -/
def permOfOctPair (p q : Oct Nat) (h : isBijective8Pair p q = true) : Equiv.Perm (Fin 8) :=
  have hok : ∀ i, i < 8 → p.get i < 8 ∧ q.get i < 8 ∧ p.get (q.get i) = i ∧ q.get (p.get i) = i := by
    unfold isBijective8Pair at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro i hi
    match i with
    | 0 => exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩
    | 1 => exact ⟨h.1.1.1.1.1.1.2.1.1.1, h.1.1.1.1.1.1.2.1.1.2, h.1.1.1.1.1.1.2.1.2, h.1.1.1.1.1.1.2.2⟩
    | 2 => exact ⟨h.1.1.1.1.1.2.1.1.1, h.1.1.1.1.1.2.1.1.2, h.1.1.1.1.1.2.1.2, h.1.1.1.1.1.2.2⟩
    | 3 => exact ⟨h.1.1.1.1.2.1.1.1, h.1.1.1.1.2.1.1.2, h.1.1.1.1.2.1.2, h.1.1.1.1.2.2⟩
    | 4 => exact ⟨h.1.1.1.2.1.1.1, h.1.1.1.2.1.1.2, h.1.1.1.2.1.2, h.1.1.1.2.2⟩
    | 5 => exact ⟨h.1.1.2.1.1.1, h.1.1.2.1.1.2, h.1.1.2.1.2, h.1.1.2.2⟩
    | 6 => exact ⟨h.1.2.1.1.1, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2⟩
    | 7 => exact ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩
    | _ + 8 => omega
  { toFun := fun x => ⟨p.get x.val, (hok x.val x.isLt).1⟩
    invFun := fun x => ⟨q.get x.val, (hok x.val x.isLt).2.1⟩
    left_inv := fun x => Fin.ext (hok x.val x.isLt).2.2.2
    right_inv := fun x => Fin.ext (hok x.val x.isLt).2.2.1 }

private lemma permOfOctPair_val (p q : Oct Nat) (h : isBijective8Pair p q = true) (x : Fin 8) :
    (permOfOctPair p q h x).val = p.get x.val := rfl

private lemma permOfOctPair_symm_val (p q : Oct Nat) (h : isBijective8Pair p q = true) (x : Fin 8) :
    ((permOfOctPair p q h).symm x).val = q.get x.val := rfl

private lemma match105_mate_val (i : Fin 105) (y : Fin 8) :
    ((match105 i).mate y).val = matchMate i.val y.val := rfl

private lemma equivMatch105_symm_val (μ : PerfMatch 8) :
    (equivMatch105.symm μ).val = encodePerfMatch μ := rfl

private lemma permMatchAux_eq_equiv (p q : Oct Nat) (h : isBijective8Pair p q = true) (i : Fin 105) :
    permMatchAux q p i.val = (equivMatch105.symm ((match105 i).permute (permOfOctPair p q h).symm)).val := by
  rw [equivMatch105_symm_val]
  unfold permMatchAux encodePerfMatch
  dsimp only []
  apply encodeMate_congr
  intro x hx
  simp only [hx, ↓reduceDIte, PerfMatch.permute, Equiv.symm_symm]
  rw [permOfOctPair_symm_val, match105_mate_val, permOfOctPair_val]
  rfl

/-- Any `f : Nat → Bool` obtained as `rowBit r` composed with an `S_8`-permutation on `Fin 105`
is uniquely determined by its 8 pivot values via `reconFromPivs`. -/
private lemma rowBit_recon (r j : Nat) (hj : j < 105) :
    rowBit r j = reconFromPivs (rowBit r) j := by
  have hpiv : ∀ m, m < 8 → pivRow m j =
      xorFin8 (fun k => bit8 (coeff105 j) k && pivRow m (piv8 k)) := by
    intro m hm
    have h := allNat_sound 105 _ (allNat_sound 8 _ pivRow_recon_ok m hm) j hj
    simpa [reconFromPivs, xorFin8] using h
  unfold rowBit reconFromPivs
  rw [hpiv 0 (by omega), hpiv 1 (by omega), hpiv 2 (by omega), hpiv 3 (by omega),
      hpiv 4 (by omega), hpiv 5 (by omega), hpiv 6 (by omega), hpiv 7 (by omega)]
  change xorFin8 (fun m => bit8 r m && xorFin8 (fun k => bit8 (coeff105 j) k && pivRow m (piv8 k))) =
    xorFin8 (fun k => bit8 (coeff105 j) k && xorFin8 (fun m => bit8 r m && pivRow m (piv8 k)))
  simp only [← xorFin8_and_const]
  rw [xorFin8_swap]
  congr 1; funext k; congr 1; funext m
  cases bit8 r m <;> cases bit8 (coeff105 j) k <;> rfl

/-- `S_8`-invariance of `MatchConnected`: permuting both matchings by `σ` preserves connectivity. -/
private lemma matchConnected_permute (σ : Equiv.Perm (Fin 8)) (μ ν : PerfMatch 8) :
    PerfMatch.MatchConnected (μ.permute σ) (ν.permute σ) ↔ PerfMatch.MatchConnected μ ν :=
  PerfMatch.matchConnected_permute_iff σ μ ν

/-- Any `S_8`-permutation of a vector `rowBit r` equals `rowBit r'` on all `j < 105` as soon as
it agrees with `rowBit r'` on the 8 pivot matchings `piv8 0 .. piv8 7`. -/
private lemma rowBit_perm_eq_of_pivs (r r' : Nat) (p q : Oct Nat) (hbij : isBijective8Pair p q = true)
    (hpivs : ∀ k, k < 8 → rowBit r (permMatchAux q p (piv8 k)) = rowBit r' (piv8 k)) :
    ∀ j : Fin 105, rowBit r (permMatchAux q p j.val) = rowBit r' j.val := by
  let σ := permOfOctPair p q hbij
  -- First show `f(j) := rowBit r (permMatchAux q p j)` satisfies `f(j) = reconFromPivs f j`!
  have hperm_hConn : ∀ (a b : Fin 105),
      hConn a.val (permMatchAux q p b.val) =
        hConn (equivMatch105.symm ((match105 a).permute σ)).val b.val := by
    intro a b
    have hlt : permMatchAux q p b.val < 105 := by
      rw [permMatchAux_eq_equiv p q hbij b]; exact (equivMatch105.symm _).isLt
    apply Bool.eq_iff_iff.mpr
    rw [hConn_iff_matchConnected a ⟨permMatchAux q p b.val, hlt⟩,
        hConn_iff_matchConnected (equivMatch105.symm ((match105 a).permute σ)) b]
    have h1 : match105 ⟨permMatchAux q p b.val, hlt⟩ = (match105 b).permute σ.symm := by
      have heq : (⟨permMatchAux q p b.val, hlt⟩ : Fin 105) =
          equivMatch105.symm ((match105 b).permute σ.symm) :=
        Fin.ext (permMatchAux_eq_equiv p q hbij b)
      rw [heq]; exact equivMatch105.apply_symm_apply _
    have h2 : match105 (equivMatch105.symm ((match105 a).permute σ)) = (match105 a).permute σ :=
      equivMatch105.apply_symm_apply _
    rw [h1, h2]
    have h3 := matchConnected_permute σ (match105 a) ((match105 b).permute σ.symm)
    have h4 : ((match105 b).permute σ.symm).permute σ = match105 b := by
      ext x; simp [PerfMatch.permute]
    rw [h4] at h3
    exact h3.symm
  have hpiv_perm_recon : ∀ (k : Nat) (hk : k < 8) (j : Fin 105),
      pivRow k (permMatchAux q p j.val) =
        reconFromPivs (fun t => pivRow k (permMatchAux q p t)) j.val := by
    intro k hk j
    have hpivk_lt : piv8 k < 105 := by match k with | 0|1|2|3|4|5|6|7 => decide | _+8 => omega
    have hpivm_lt : ∀ m, m < 8 → piv8 m < 105 := fun m hm => by
      match m with | 0|1|2|3|4|5|6|7 => decide | _+8 => omega
    let a : Fin 105 := equivMatch105.symm ((match105 ⟨piv8 k, hpivk_lt⟩).permute σ)
    have hpt : ∀ (t : Nat) (ht : t < 105), pivRow k (permMatchAux q p t) = hConn a.val t := by
      intro t ht
      have hlt : permMatchAux q p t < 105 := by
        rw [permMatchAux_eq_equiv p q hbij ⟨t, ht⟩]; exact (equivMatch105.symm _).isLt
      have hpr := allNat_sound 105 _ (allNat_sound 8 _ pivRow_eq_hConn_ok k hk) (permMatchAux q p t) hlt
      simp only [beq_iff_eq] at hpr
      rw [hpr]
      exact hperm_hConn ⟨piv8 k, hpivk_lt⟩ ⟨t, ht⟩
    rw [hpt j.val j.isLt]
    unfold reconFromPivs
    dsimp only []
    rw [hpt (piv8 0) (hpivm_lt 0 (by omega)), hpt (piv8 1) (hpivm_lt 1 (by omega)),
        hpt (piv8 2) (hpivm_lt 2 (by omega)), hpt (piv8 3) (hpivm_lt 3 (by omega)),
        hpt (piv8 4) (hpivm_lt 4 (by omega)), hpt (piv8 5) (hpivm_lt 5 (by omega)),
        hpt (piv8 6) (hpivm_lt 6 (by omega)), hpt (piv8 7) (hpivm_lt 7 (by omega))]
    rw [hConn_symm a.val j.val a.isLt j.isLt, hConn_eq_rowBit j.val a.val j.isLt a.isLt]
    unfold rowBit
    have hpr2 : ∀ m, m < 8 → pivRow m a.val = hConn a.val (piv8 m) := by
      intro m hm
      have h1 := allNat_sound 105 _ (allNat_sound 8 _ pivRow_eq_hConn_ok m hm) a.val a.isLt
      simp only [beq_iff_eq] at h1
      rw [h1, hConn_symm _ _ (hpivm_lt m hm) a.isLt]
    rw [hpr2 0 (by omega), hpr2 1 (by omega), hpr2 2 (by omega), hpr2 3 (by omega),
        hpr2 4 (by omega), hpr2 5 (by omega), hpr2 6 (by omega), hpr2 7 (by omega)]
  intro j
  -- Rewrite LHS via `reconFromPivs` and match with `rowBit_recon r' j`!
  have hlhs : rowBit r (permMatchAux q p j.val) =
      reconFromPivs (fun t => rowBit r (permMatchAux q p t)) j.val := by
    unfold rowBit
    rw [hpiv_perm_recon 0 (by omega) j, hpiv_perm_recon 1 (by omega) j,
        hpiv_perm_recon 2 (by omega) j, hpiv_perm_recon 3 (by omega) j,
        hpiv_perm_recon 4 (by omega) j, hpiv_perm_recon 5 (by omega) j,
        hpiv_perm_recon 6 (by omega) j, hpiv_perm_recon 7 (by omega) j]
    unfold reconFromPivs
    change xorFin8 (fun m => bit8 r m && xorFin8 (fun k => bit8 (coeff105 j.val) k && pivRow m (permMatchAux q p (piv8 k)))) =
      xorFin8 (fun k => bit8 (coeff105 j.val) k && xorFin8 (fun m => bit8 r m && pivRow m (permMatchAux q p (piv8 k))))
    simp only [← xorFin8_and_const]
    rw [xorFin8_swap]
    congr 1; funext k; congr 1; funext m
    cases bit8 r m <;> cases bit8 (coeff105 j.val) k <;> rfl
  rw [hlhs, rowBit_recon r' j.val j.isLt]
  unfold reconFromPivs
  dsimp only []
  rw [hpivs 0 (by omega), hpivs 1 (by omega), hpivs 2 (by omega), hpivs 3 (by omega),
      hpivs 4 (by omega), hpivs 5 (by omega), hpivs 6 (by omega), hpivs 7 (by omega)]

/-- Transport a `Valid448` at `(rowBit rx, rowBit ry)` by `(p, q)` to `(rowBit rx', rowBit ry')`
whenever the permuted profiles agree on the 8 pivot matchings. -/
private def transportValid448 {kind : Criterion} {rx ry rx' ry' : Nat} (p q : Oct Nat) (hbij : isBijective8Pair p q = true)
    (hX : ∀ k, k < 8 → rowBit rx (permMatchAux q p (piv8 k)) = rowBit rx' (piv8 k))
    (hY : ∀ k, k < 8 → rowBit ry (permMatchAux q p (piv8 k)) = rowBit ry' (piv8 k))
    (v : Valid448 (fun M => rowBit rx (equivMatch105.symm M).val)
                  (fun M => rowBit ry (equivMatch105.symm M).val) kind) :
    Valid448 (fun M => rowBit rx' (equivMatch105.symm M).val)
             (fun M => rowBit ry' (equivMatch105.symm M).val) kind := by
  let σ := permOfOctPair p q hbij
  have hAX : (fun M : PerfMatch 8 => rowBit rx (equivMatch105.symm (M.permute σ.symm)).val) =
      (fun M : PerfMatch 8 => rowBit rx' (equivMatch105.symm M).val) := by
    funext M
    have h1 := rowBit_perm_eq_of_pivs rx rx' p q hbij hX (equivMatch105.symm M)
    rw [permMatchAux_eq_equiv p q hbij (equivMatch105.symm M)] at h1
    rw [show match105 (equivMatch105.symm M) = M from equivMatch105.apply_symm_apply M] at h1
    exact h1
  have hAY : (fun M : PerfMatch 8 => rowBit ry (equivMatch105.symm (M.permute σ.symm)).val) =
      (fun M : PerfMatch 8 => rowBit ry' (equivMatch105.symm M).val) := by
    funext M
    have h1 := rowBit_perm_eq_of_pivs ry ry' p q hbij hY (equivMatch105.symm M)
    rw [permMatchAux_eq_equiv p q hbij (equivMatch105.symm M)] at h1
    rw [show match105 (equivMatch105.symm M) = M from equivMatch105.apply_symm_apply M] at h1
    exact h1
  have hv' := v.permute σ
  rw [hAX, hAY] at hv'
  exact hv'

/-- Shorthand for a `Valid448` model at row-space indices `(rx, ry)`. -/
abbrev Valid448Row (rx ry : Nat) (kind : Criterion := .support) :=
  Valid448 (fun M => rowBit rx (equivMatch105.symm M).val)
           (fun M => rowBit ry (equivMatch105.symm M).val) kind

/-- Both criteria admit the same two-stage permutation reduction. -/
theorem data_to_canonical_orbit (m : EightCutParityData) {kind : Criterion}
    (hk : Admissible m kind) :
    ∃ o, o < 13 ∧ Nonempty (Valid448Row (orbRep o).1 (orbRep o).2 kind) := by
  let rx := packCoords m.xX
  let ry := packCoords m.xY
  have hrx_lt : rx < 256 := packCoords_lt m.xX
  have hry_lt : ry < 256 := packCoords_lt m.xY
  have hpair : pair8 rx ry = true := by
    rw [← pairing_eq_pair8 m.xX m.xY]
    exact decide_eq_true m.hpairing
  have hrx_ne0 : rx ≠ 0 := by
    intro h0; rw [h0] at hpair
    have : pair8 0 ry = false := by unfold pair8 bit8; simp
    rw [this] at hpair; cases hpair
  -- Stage 1: map `rx` to `canonX c` (`c < 3`) via `(p1, q1) = stage1Perm rx`
  have hs1 := stage1_ok rx hrx_lt
  unfold checkStage1Entry at hs1
  have hrx_beq : (rx == 0) = false := beq_false_of_ne hrx_ne0
  rw [hrx_beq] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1
  rcases hsp1 : stage1Perm rx with ⟨p1, q1⟩
  rw [hsp1] at hs1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
  let c := stage1Rep rx
  have hc_lt : c < 3 := hs1.1.1
  have hbij1 : isBijective8Pair p1 q1 = true := hs1.1.2
  have hs1_pivs : ∀ k, k < 8 → rowBit rx (permMatchAux q1 p1 (piv8 k)) = rowBit (canonX c) (piv8 k) := by
    intro k hk
    have h := allNat_sound 8 _ hs1.2 k hk
    simpa using h
  -- Compute permuted `ry1` via `pivToR (pivMask ...)`
  let σ1 := permOfOctPair p1 q1 hbij1
  let pmY1 := pivMask (fun j => rowBit ry (permMatchAux q1 p1 j))
  have hpmY1_lt : pmY1 < 256 := (bit8_pack8 (fun m => rowBit ry (permMatchAux q1 p1 (piv8 m)))).1
  let ry1 := pivToR pmY1
  have hry1_lt : ry1 < 256 := (pivToR_ok pmY1 hpmY1_lt).1
  have hry1_pivs : ∀ k, k < 8 → rowBit ry (permMatchAux q1 p1 (piv8 k)) = rowBit ry1 (piv8 k) := by
    intro k hk
    have hb := (pivToR_ok pmY1 hpmY1_lt).2 k hk
    have hbit : bit8 pmY1 k = rowBit ry (permMatchAux q1 p1 (piv8 k)) :=
      (bit8_pack8 (fun m => rowBit ry (permMatchAux q1 p1 (piv8 m)))).2 k hk
    rw [← hb, hbit]
  -- Prove `pair8 (canonX c) ry1 = true` via `S_8`-invariance of `hpairing` on `(xX ∘ σ1⁻¹, xY ∘ σ1⁻¹)`!
  let xX1 : PerfMatch 8 → Bool := fun M => m.xX (M.permute σ1.symm)
  let xY1 : PerfMatch 8 → Bool := fun M => m.xY (M.permute σ1.symm)
  have hpair_x1 : pair8 (packCoords xX1) (packCoords xY1) = true := by
    rw [← pairing_eq_pair8 xX1 xY1]
    apply decide_eq_true
    let e : (PerfMatch 8 × PerfMatch 8) ≃ (PerfMatch 8 × PerfMatch 8) :=
      { toFun := fun q => (q.1.permute σ1.symm, q.2.permute σ1.symm)
        invFun := fun q => (q.1.permute σ1, q.2.permute σ1)
        left_inv := fun q => Prod.ext (by ext x; simp [PerfMatch.permute]) (by ext x; simp [PerfMatch.permute])
        right_inv := fun q => Prod.ext (by ext x; simp [PerfMatch.permute]) (by ext x; simp [PerfMatch.permute]) }
    have hodd := (odd_card_equiv e (fun q => PerfMatch.MatchConnected q.1 q.2 ∧ m.xX q.1 = true ∧ m.xY q.2 = true)).mp (by convert m.hpairing)
    convert hodd using 2
    ext q; simp only [mem_filter, mem_univ, true_and, e, Equiv.coe_fn_mk, xX1, xY1]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(matchConnected_permute σ1.symm q.1 q.2).mpr h1, h2, h3⟩,
           fun ⟨h1, h2, h3⟩ => ⟨(matchConnected_permute σ1.symm q.1 q.2).mp h1, h2, h3⟩⟩
  -- Show `rowBit (packCoords xX1) = rowBit (canonX c)` and `rowBit (packCoords xY1) = rowBit ry1`!
  have hprof_perm : ∀ (x : PerfMatch 8 → Bool) (r' : Nat),
      (∀ k, k < 8 → rowBit (packCoords x) (permMatchAux q1 p1 (piv8 k)) = rowBit r' (piv8 k)) →
      ∀ j : Fin 105, rowBit (packCoords (fun M => x (M.permute σ1.symm))) j.val = rowBit r' j.val := by
    intro x r' hp j
    rw [← profile_eq_rowBit (fun M => x (M.permute σ1.symm)) j]
    let eM : PerfMatch 8 ≃ PerfMatch 8 :=
      { toFun := fun M => M.permute σ1.symm
        invFun := fun M => M.permute σ1
        left_inv := fun M => by ext z; simp [PerfMatch.permute]
        right_inv := fun M => by ext z; simp [PerfMatch.permute] }
    have hEq : decide (Odd (univ.filter fun μ : PerfMatch 8 =>
          PerfMatch.MatchConnected μ (match105 j) ∧ x (μ.permute σ1.symm) = true).card) =
        decide (Odd (univ.filter fun μ : PerfMatch 8 =>
          PerfMatch.MatchConnected μ ((match105 j).permute σ1.symm) ∧ x μ = true).card) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      rw [odd_card_equiv eM (fun μ => PerfMatch.MatchConnected μ ((match105 j).permute σ1.symm) ∧ x μ = true)]
      have hf : (univ.filter fun μ : PerfMatch 8 =>
          PerfMatch.MatchConnected μ (match105 j) ∧ x (μ.permute σ1.symm) = true) =
        (univ.filter fun μ : PerfMatch 8 =>
          PerfMatch.MatchConnected (eM μ) ((match105 j).permute σ1.symm) ∧ x (eM μ) = true) := by
        ext μ; simp only [mem_filter, mem_univ, true_and, eM, Equiv.coe_fn_mk]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(matchConnected_permute σ1.symm _ _).mpr h1, h2⟩,
               fun ⟨h1, h2⟩ => ⟨(matchConnected_permute σ1.symm _ _).mp h1, h2⟩⟩
      rw [hf]
    rw [hEq]
    have hidx : (match105 j).permute σ1.symm = match105 (equivMatch105.symm ((match105 j).permute σ1.symm)) :=
      (equivMatch105.apply_symm_apply _).symm
    rw [hidx, profile_eq_rowBit x]
    rw [← permMatchAux_eq_equiv p1 q1 hbij1 j]
    exact rowBit_perm_eq_of_pivs (packCoords x) r' p1 q1 hbij1 hp j
  -- Prove `packCoords xX1 = canonX c` and `packCoords xY1 = ry1` via `pivToR` injectivity!
  have rowBit_inj : ∀ r1 r2 : Nat, r1 < 256 → r2 < 256 →
      (∀ k, k < 8 → rowBit r1 (piv8 k) = rowBit r2 (piv8 k)) → r1 = r2 := by
    intro r1 r2 hr1 hr2 hEq
    let f : Fin 256 → Fin 256 := fun r => ⟨pivMask (rowBit r.val), (bit8_pack8 (fun m => rowBit r.val (piv8 m))).1⟩
    let g : Fin 256 → Fin 256 := fun pm => ⟨pivToR pm.val, (pivToR_ok pm.val pm.isLt).1⟩
    have hfg : Function.RightInverse g f := by
      intro pm
      apply Fin.ext
      change pivMask (rowBit (pivToR pm.val)) = pm.val
      have hbits : ∀ k, k < 8 → bit8 (pivMask (rowBit (pivToR pm.val))) k = bit8 pm.val k := by
        intro k hk
        rw [pivMask_eq_pack8, (bit8_pack8 (fun m => rowBit (pivToR pm.val) (piv8 m))).2 k hk]
        exact ((pivToR_ok pm.val pm.isLt).2 k hk).symm
      have hmod : ∀ u v : Nat, ((u % 2 == 1) = (v % 2 == 1)) → u % 2 = v % 2 := by
        intro u v h
        have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
        have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv] at h ⊢
      have h256 : ∀ a b : Nat, a < 256 → b < 256 → (∀ k, k < 8 → bit8 a k = bit8 b k) → a = b := by
        intro a b ha hb hba
        have m0 := hmod a b (hba 0 (by omega))
        have m1 := hmod (a / 2) (b / 2) (hba 1 (by omega))
        have m2 := hmod (a / 4) (b / 4) (hba 2 (by omega))
        have m3 := hmod (a / 8) (b / 8) (hba 3 (by omega))
        have m4 := hmod (a / 16) (b / 16) (hba 4 (by omega))
        have m5 := hmod (a / 32) (b / 32) (hba 5 (by omega))
        have m6 := hmod (a / 64) (b / 64) (hba 6 (by omega))
        have m7 := hmod (a / 128) (b / 128) (hba 7 (by omega))
        omega
      exact h256 _ _ (bit8_pack8 (fun m => rowBit (pivToR pm.val) (piv8 m))).1 pm.isLt hbits
    have hf_inj : Function.Injective f := (Finite.injective_iff_surjective.mpr hfg.surjective)
    have hfeq : f ⟨r1, hr1⟩ = f ⟨r2, hr2⟩ := by
      apply Fin.ext; dsimp [f, pivMask]
      rw [hEq 0 (by omega), hEq 1 (by omega), hEq 2 (by omega), hEq 3 (by omega),
          hEq 4 (by omega), hEq 5 (by omega), hEq 6 (by omega), hEq 7 (by omega)]
    exact congrArg Fin.val (hf_inj hfeq)
  have hpiv_lt : ∀ k, k < 8 → piv8 k < 105 := fun k hk => by
    match k with | 0|1|2|3|4|5|6|7 => decide | _+8 => omega
  have hcx_lt : canonX c < 256 := by match c with | 0|1|2 => decide | _+3 => omega
  have hxX1_eq : packCoords xX1 = canonX c :=
    rowBit_inj _ _ (packCoords_lt xX1) hcx_lt
      (fun k hk => hprof_perm m.xX (canonX c) hs1_pivs ⟨piv8 k, hpiv_lt k hk⟩)
  have hxY1_eq : packCoords xY1 = ry1 :=
    rowBit_inj _ _ (packCoords_lt xY1) hry1_lt
      (fun k hk => hprof_perm m.xY ry1 hry1_pivs ⟨piv8 k, hpiv_lt k hk⟩)
  have hpair1 : pair8 (canonX c) ry1 = true := by
    rw [← hxX1_eq, ← hxY1_eq]; exact hpair_x1
  -- Carry the additional criterion through the first permutation.
  have hv1 : Valid448Row (canonX c) ry1 kind :=
    transportValid448 p1 q1 hbij1 hs1_pivs hry1_pivs (ofParityData m hk)
  -- Stage 2: map `(canonX c, ry1)` to `orbRep o` (`o < 13`) via `(p2, q2) = stage2Perm c ry1`
  have hs2 := stage2_ok c ry1 hc_lt hry1_lt
  unfold checkStage2Entry at hs2
  rw [hpair1] at hs2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs2
  let o := stage2Orb c ry1
  rcases hsp2 : stage2Perm c ry1 with ⟨p2, q2⟩
  rcases horb : orbRep o with ⟨ox, oy⟩
  change (let (p, q) := stage2Perm c ry1; let (ox, oy) := orbRep o; _) = true at hs2
  rw [hsp2, horb] at hs2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs2
  rcases hs2 with ⟨⟨⟨⟨ho_lt, _⟩, hbij2⟩, hX2⟩, hY2⟩
  have hs2_pivsX : ∀ k, k < 8 →
      rowBit (canonX c) (permMatchAux q2 p2 (piv8 k)) = rowBit (orbRep o).1 (piv8 k) := by
    intro k hk; rw [horb]; have h := allNat_sound 8 _ hX2 k hk; simpa using h
  have hs2_pivsY : ∀ k, k < 8 →
      rowBit ry1 (permMatchAux q2 p2 (piv8 k)) = rowBit (orbRep o).2 (piv8 k) := by
    intro k hk; rw [horb]; have h := allNat_sound 8 _ hY2 k hk; simpa using h
  exact ⟨o, ho_lt, ⟨transportValid448 p2 q2 hbij2 hs2_pivsX hs2_pivsY hv1⟩⟩

/-- Specialization to the original matching obstruction. -/
theorem parityModel_to_canonical_orbit (m : EightCutParityModel) :
    ∃ o, o < 13 ∧ Nonempty (Valid448Row (orbRep o).1 (orbRep o).2) :=
  data_to_canonical_orbit m.toEightCutParityData (support_admissible m)

/-! ### 5. Semantic valuation and soundness of `origClause` / `checkOrigRange` -/

/-- Boolean valuation `σ : Nat → Bool` on variables `0..447` extracted from `Valid448Row rx ry`. -/
noncomputable def toValuation {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) (var : Nat) : Bool :=
  if h1 : var < 28 then
    v.u (pair28Sym2 var h1)
  else if h2 : var < 238 then
    let b := (var - 28) / 3
    let t := (var - 28) % 3
    decide (∃ μ : PerfMatch 4, μ ≠ fin4Match t ∧ v.twoCovX (blockEmb b (by omega)) μ = true)
  else if h3 : var < 448 then
    let b := (var - 238) / 3
    let t := (var - 238) % 3
    decide (∃ μ : PerfMatch 4, μ ≠ fin4Match t ∧ v.twoCovY (blockEmb b (by omega)) μ = true)
  else false

lemma evalLit_posU {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {e : Nat} (he : e < 28) :
    evalLit (toValuation v) (posU e) = v.u (pair28Sym2 e he) := by
  unfold evalLit posU toValuation
  have hm : (2 * e) % 2 = 0 := by omega
  have hd : (2 * e) / 2 = e := by omega
  simp [hm, hd, he]

lemma evalLit_negU {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {e : Nat} (he : e < 28) :
    evalLit (toValuation v) (negU e) = !(v.u (pair28Sym2 e he)) := by
  unfold evalLit negU toValuation
  have hm : (2 * e + 1) % 2 = 1 := by omega
  have hd : (2 * e + 1) / 2 = e := by omega
  simp [hm, hd, he]

lemma evalLit_posPX {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {b t : Nat} (hb : b < 70) (ht : t < 3) :
    evalLit (toValuation v) (posPX b t) =
      decide (∃ μ : PerfMatch 4, μ ≠ fin4Match t ∧ v.twoCovX (blockEmb b hb) μ = true) := by
  unfold evalLit posPX toValuation
  have hlt1 : ¬ (28 + 3 * b + t < 28) := by omega
  have hlt2 : 28 + 3 * b + t < 238 := by omega
  have hdiv : (28 + 3 * b + t - 28) / 3 = b := by omega
  have hmod : (28 + 3 * b + t - 28) % 3 = t := by omega
  have hm : (2 * (28 + 3 * b + t)) % 2 = 0 := by omega
  have hd : (2 * (28 + 3 * b + t)) / 2 = 28 + 3 * b + t := by omega
  simp [hm, hd, hlt1, hlt2, hdiv, hmod]

private lemma evalLit_negPX {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {b t : Nat} (hb : b < 70) (ht : t < 3) :
    evalLit (toValuation v) (negPX b t) =
      !(decide (∃ μ : PerfMatch 4, μ ≠ fin4Match t ∧ v.twoCovX (blockEmb b hb) μ = true)) := by
  unfold evalLit negPX toValuation
  have hlt1 : ¬ (28 + 3 * b + t < 28) := by omega
  have hlt2 : 28 + 3 * b + t < 238 := by omega
  have hdiv : (28 + 3 * b + t - 28) / 3 = b := by omega
  have hmod : (28 + 3 * b + t - 28) % 3 = t := by omega
  have hm : (2 * (28 + 3 * b + t) + 1) % 2 = 1 := by omega
  have hd : (2 * (28 + 3 * b + t) + 1) / 2 = 28 + 3 * b + t := by omega
  simp [hm, hd, hlt1, hlt2, hdiv, hmod]

lemma evalLit_posPY {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {b t : Nat} (hb : b < 70) (ht : t < 3) :
    evalLit (toValuation v) (posPY b t) =
      decide (∃ μ : PerfMatch 4, μ ≠ fin4Match t ∧ v.twoCovY (blockEmb b hb) μ = true) := by
  unfold evalLit posPY toValuation
  have hlt1 : ¬ (238 + 3 * b + t < 28) := by omega
  have hlt2 : ¬ (238 + 3 * b + t < 238) := by omega
  have hlt3 : 238 + 3 * b + t < 448 := by omega
  have hdiv : (238 + 3 * b + t - 238) / 3 = b := by omega
  have hmod : (238 + 3 * b + t - 238) % 3 = t := by omega
  have hm : (2 * (238 + 3 * b + t)) % 2 = 0 := by omega
  have hd : (2 * (238 + 3 * b + t)) / 2 = 238 + 3 * b + t := by omega
  simp [hm, hd, hlt1, hlt2, hlt3, hdiv, hmod]

private lemma evalLit_negPY {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {b t : Nat} (hb : b < 70) (ht : t < 3) :
    evalLit (toValuation v) (negPY b t) =
      !(decide (∃ μ : PerfMatch 4, μ ≠ fin4Match t ∧ v.twoCovY (blockEmb b hb) μ = true)) := by
  unfold evalLit negPY toValuation
  have hlt1 : ¬ (238 + 3 * b + t < 28) := by omega
  have hlt2 : ¬ (238 + 3 * b + t < 238) := by omega
  have hlt3 : 238 + 3 * b + t < 448 := by omega
  have hdiv : (238 + 3 * b + t - 238) / 3 = b := by omega
  have hmod : (238 + 3 * b + t - 238) % 3 = t := by omega
  have hm : (2 * (238 + 3 * b + t) + 1) % 2 = 1 := by omega
  have hd : (2 * (238 + 3 * b + t) + 1) / 2 = 238 + 3 * b + t := by omega
  simp [hm, hd, hlt1, hlt2, hlt3, hdiv, hmod]

private lemma block_excl_triple {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {b : Nat} (hb : b < 70)
    (iX1 iX2 iY : Nat) (h01 : iX1 ≠ iX2) (h02 : iX1 ≠ iY) (h12 : iX2 ≠ iY)
    (hi1 : iX1 < 3) (hi2 : iX2 < 3) (hi3 : iY < 3) :
    ¬ ((∃ μ : PerfMatch 4, μ ≠ fin4Match iX1 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
       (∃ μ : PerfMatch 4, μ ≠ fin4Match iX2 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
       (∃ μ : PerfMatch 4, μ ≠ fin4Match iY ∧ v.twoCovY (blockEmb b hb) μ = true)) := by
  rintro ⟨⟨μ1, hne1, hX1⟩, ⟨μ2, hne2, hX2⟩, ⟨μY, hneY, hY⟩⟩
  have hY_cases : μY = fin4Match iX1 ∨ μY = fin4Match iX2 := by
    have hall := FourCut.perfMatch4_cases μY
    have hf : ∀ t < 3, fin4Match t = FourCut.matchI ∨ fin4Match t = FourCut.matchII ∨ fin4Match t = FourCut.matchIII := by
      intro t ht; match t with | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl) | _+3 => omega
    match iX1, iX2, iY with
    | 0, 1, 2 | 1, 0, 2 | 0, 2, 1 | 2, 0, 1 | 1, 2, 0 | 2, 1, 0 =>
      rcases hall with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hneY
    | 0, 0, _ | 1, 1, _ | 2, 2, _ | 0, _, 0 | 1, _, 1 | 2, _, 2 | _, 0, 0 | _, 1, 1 | _, 2, 2 => omega
    | _+3, _, _ | _, _+3, _ | _, _, _+3 => omega
  rcases hY_cases with rfl | rfl
  · have := v.htwoCov_excl (blockEmb b hb) μ1 (fin4Match iX1) hne1 hX1
    rw [this] at hY; cases hY
  · have := v.htwoCov_excl (blockEmb b hb) μ2 (fin4Match iX2) hne2 hX2
    rw [this] at hY; cases hY

private lemma block_excl_triple_symm {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {b : Nat} (hb : b < 70)
    (iY1 iY2 iX : Nat) (h01 : iY1 ≠ iY2) (h02 : iY1 ≠ iX) (h12 : iY2 ≠ iX)
    (hi1 : iY1 < 3) (hi2 : iY2 < 3) (hi3 : iX < 3) :
    ¬ ((∃ μ : PerfMatch 4, μ ≠ fin4Match iY1 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
       (∃ μ : PerfMatch 4, μ ≠ fin4Match iY2 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
       (∃ μ : PerfMatch 4, μ ≠ fin4Match iX ∧ v.twoCovX (blockEmb b hb) μ = true)) := by
  rintro ⟨⟨μ1, hne1, hY1⟩, ⟨μ2, hne2, hY2⟩, ⟨μX, hneX, hX⟩⟩
  have hX_cases : μX = fin4Match iY1 ∨ μX = fin4Match iY2 := by
    have hall := FourCut.perfMatch4_cases μX
    match iY1, iY2, iX with
    | 0, 1, 2 | 1, 0, 2 | 0, 2, 1 | 2, 0, 1 | 1, 2, 0 | 2, 1, 0 =>
      rcases hall with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hneX
    | 0, 0, _ | 1, 1, _ | 2, 2, _ | 0, _, 0 | 1, _, 1 | 2, _, 2 | _, 0, 0 | _, 1, 1 | _, 2, 2 => omega
    | _+3, _, _ | _, _+3, _ | _, _, _+3 => omega
  rcases hX_cases with rfl | rfl
  · have := v.htwoCov_excl (blockEmb b hb) (fin4Match iY1) μ1 hne1.symm hX
    rw [this] at hY1; cases hY1
  · have := v.htwoCov_excl (blockEmb b hb) (fin4Match iY2) μ2 hne2.symm hX
    rw [this] at hY2; cases hY2

private lemma pair28_inj {e1 e2 : Nat} (h1 : e1 < 28) (h2 : e2 < 28)
    (heq : pair28Sym2 e1 h1 = pair28Sym2 e2 h2) : e1 = e2 := by
  -- Check `pair28` is strictly injective on `0..27` via `allNat 28`!
  have hstrict : allNat 28 (fun a => allNat 28 (fun b =>
      if a == b then true else pair28 a != pair28 b)) = true := rfl
  by_contra hne
  have hne' := allNat_sound 28 _ (allNat_sound 28 _ hstrict e1 h1) e2 h2
  have hbeq : (e1 == e2) = false := beq_false_of_ne hne
  rw [hbeq] at hne'; simp only [Bool.false_eq_true, ↓reduceIte] at hne'
  have hne_pair : pair28 e1 ≠ pair28 e2 := by simpa using hne'
  have hs1 := pair28_strict e1 h1
  have hs2 := pair28_strict e2 h2
  unfold pair28Sym2 at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · apply hne_pair; exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
  · have ha' : (pair28 e1).1 = (pair28 e2).2 := congrArg Fin.val ha
    have hb' : (pair28 e1).2 = (pair28 e2).1 := congrArg Fin.val hb
    omega

private lemma edgeOk_unpack (m : Oct Nat) (e : Nat)
    (h : (decide (e < 28) && match pair28 e with | (a, b) => decide (a < b) && decide (b < 8) && (m.get a == b)) = true) :
    e < 28 ∧ (pair28 e).1 < (pair28 e).2 ∧ (pair28 e).2 < 8 ∧ m.get (pair28 e).1 = (pair28 e).2 := by
  rcases hp : pair28 e with ⟨a, b⟩
  rw [hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩

private lemma matchEdges_props (mi : Nat) (hmi : mi < 105) :
    let (e0, e1, e2, e3) := matchEdges mi
    ∃ (h0 : e0 < 28) (h1 : e1 < 28) (h2 : e2 < 28) (h3 : e3 < 28),
      pair28Sym2 e0 h0 ∈ (match105 ⟨mi, hmi⟩).pairs ∧
      pair28Sym2 e1 h1 ∈ (match105 ⟨mi, hmi⟩).pairs ∧
      pair28Sym2 e2 h2 ∈ (match105 ⟨mi, hmi⟩).pairs ∧
      pair28Sym2 e3 h3 ∈ (match105 ⟨mi, hmi⟩).pairs ∧
      pair28Sym2 e0 h0 ≠ pair28Sym2 e1 h1 ∧
      pair28Sym2 e0 h0 ≠ pair28Sym2 e2 h2 ∧
      pair28Sym2 e0 h0 ≠ pair28Sym2 e3 h3 ∧
      pair28Sym2 e1 h1 ≠ pair28Sym2 e2 h2 ∧
      pair28Sym2 e1 h1 ≠ pair28Sym2 e3 h3 ∧
      pair28Sym2 e2 h2 ≠ pair28Sym2 e3 h3 := by
  have hrow := allNat_sound 105 checkMatchRow match105_tables_ok mi hmi
  unfold checkMatchRow at hrow
  rcases hme : matchEdges mi with ⟨e0, e1, e2, e3⟩
  rw [hme] at hrow
  dsimp only [] at hrow ⊢
  simp only [Bool.and_eq_true] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨_, _⟩, hed⟩, _⟩, _⟩, _⟩
  rcases hed with ⟨⟨⟨⟨⟨⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  simp only [bne_iff_ne] at h01 h02 h03 h12 h13 h23
  obtain ⟨h0, ha0, hb0, hm0⟩ := edgeOk_unpack (get3 matchMateTbl mi) e0 (by simpa [Bool.and_eq_true] using he0)
  obtain ⟨h1, ha1, hb1, hm1⟩ := edgeOk_unpack (get3 matchMateTbl mi) e1 (by simpa [Bool.and_eq_true] using he1)
  obtain ⟨h2, ha2, hb2, hm2⟩ := edgeOk_unpack (get3 matchMateTbl mi) e2 (by simpa [Bool.and_eq_true] using he2)
  obtain ⟨h3, ha3, hb3, hm3⟩ := edgeOk_unpack (get3 matchMateTbl mi) e3 (by simpa [Bool.and_eq_true] using he3)
  have hmem : ∀ e (he : e < 28),
      (pair28 e).1 < (pair28 e).2 → (pair28 e).2 < 8 → (get3 matchMateTbl mi).get (pair28 e).1 = (pair28 e).2 →
      pair28Sym2 e he ∈ (match105 ⟨mi, hmi⟩).pairs := by
    intro e he hlt1 hlt2 hmate
    unfold PerfMatch.pairs pair28Sym2
    refine mem_image.mpr ⟨⟨(pair28 e).1, by omega⟩, mem_univ _, ?_⟩
    congr 1; apply Fin.ext; exact hmate
  refine ⟨h0, h1, h2, h3,
    hmem e0 h0 ha0 hb0 hm0, hmem e1 h1 ha1 hb1 hm1, hmem e2 h2 ha2 hb2 hm2, hmem e3 h3 ha3 hb3 hm3,
    fun h => h01 (pair28_inj _ _ h), fun h => h02 (pair28_inj _ _ h), fun h => h03 (pair28_inj _ _ h),
    fun h => h12 (pair28_inj _ _ h), fun h => h13 (pair28_inj _ _ h), fun h => h23 (pair28_inj _ _ h)⟩

private lemma split_block_compat (mi sp side : Nat) (hmi : mi < 105) :
    let (s0, s1, s2) := matchSplits mi
    let (b1, t1, b2, t2) := match sp with | 0 => s0 | 1 => s1 | _ => s2
    let (b, t) := if side == 0 then (b1, t1) else (b2, t2)
    let (ea, eb) := splitEdgePair mi sp (if side == 0 then 0 else 1)
    ∃ (hb : b < 70) (_ : t < 3) (hea : ea < 28) (heb : eb < 28),
      (∀ k : Fin 4, (match105 ⟨mi, hmi⟩).mate (blockEmb b hb k) = blockEmb b hb ((fin4Match t).mate k)) ∧
      (fin4Match t).pairs.image (Sym2.map (blockEmb b hb)) =
        {pair28Sym2 ea hea, pair28Sym2 eb heb} := by
  have hrow := allNat_sound 105 checkMatchRow match105_tables_ok mi hmi
  unfold checkMatchRow at hrow
  rcases hme : matchEdges mi with ⟨e0, e1, e2, e3⟩
  rcases hms : matchSplits mi with ⟨s0, s1, s2⟩
  rw [hme, hms] at hrow
  dsimp only [] at hrow ⊢
  have ⟨hrow4, hsp2⟩ := (Bool.and_eq_true _ _).mp hrow
  have ⟨hrow3, hsp1⟩ := (Bool.and_eq_true _ _).mp hrow4
  have ⟨hrow2, hsp0⟩ := (Bool.and_eq_true _ _).mp hrow3
  have ⟨_, hed_raw⟩ := (Bool.and_eq_true _ _).mp hrow2
  simp only [Bool.and_eq_true] at hed_raw
  rcases hed_raw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  obtain ⟨h0, _, _, hm0⟩ := edgeOk_unpack (get3 matchMateTbl mi) e0 (by simpa [Bool.and_eq_true] using he0)
  obtain ⟨h1, _, _, hm1⟩ := edgeOk_unpack (get3 matchMateTbl mi) e1 (by simpa [Bool.and_eq_true] using he1)
  obtain ⟨h2, _, _, hm2⟩ := edgeOk_unpack (get3 matchMateTbl mi) e2 (by simpa [Bool.and_eq_true] using he2)
  obtain ⟨h3, _, _, hm3⟩ := edgeOk_unpack (get3 matchMateTbl mi) e3 (by simpa [Bool.and_eq_true] using he3)
  have hmain : ∀ (b t ea eb ba bc bd be : Nat) (hb : b < 70) (_ : t < 3) (hea : ea < 28) (heb : eb < 28),
      block70 b = (ba, bc, bd, be) →
      (get3 matchMateTbl mi).get (pair28 ea).1 = (pair28 ea).2 →
      (get3 matchMateTbl mi).get (pair28 eb).1 = (pair28 eb).2 →
      (match t with
        | 0 => ((ba, bc) = pair28 ea ∧ (bd, be) = pair28 eb) ∨ ((ba, bc) = pair28 eb ∧ (bd, be) = pair28 ea)
        | 1 => ((ba, bd) = pair28 ea ∧ (bc, be) = pair28 eb) ∨ ((ba, bd) = pair28 eb ∧ (bc, be) = pair28 ea)
        | _ => ((ba, be) = pair28 ea ∧ (bc, bd) = pair28 eb) ∨ ((ba, be) = pair28 eb ∧ (bc, bd) = pair28 ea)) →
      (∀ k : Fin 4, (match105 ⟨mi, hmi⟩).mate (blockEmb b hb k) = blockEmb b hb ((fin4Match t).mate k)) ∧
      (fin4Match t).pairs.image (Sym2.map (blockEmb b hb)) =
        {pair28Sym2 ea hea, pair28Sym2 eb heb} := by
    intro b t ea eb ba bc bd be hb ht hea heb hb70 hma hmb hpair_eq
    have hinv := matchRow_inv_all mi hmi
    have hblk := block70_strict b hb
    rw [hb70] at hblk; dsimp only [] at hblk
    have hpa_sym : ∀ u v : Nat, u < 8 → v < 8 → (get3 matchMateTbl mi).get u = v →
        (get3 matchMateTbl mi).get v = u := by
      intro u v hu _ huv
      have := (hinv u hu).2.2
      rwa [show matchMate mi u = v from huv] at this
    have hmate_pair : ∀ (x y : Nat) (hx : x < 8) (hy : y < 8),
        ((x, y) = pair28 ea ∨ (x, y) = pair28 eb) →
        (get3 matchMateTbl mi).get x = y ∧ (get3 matchMateTbl mi).get y = x := by
      intro x y hx hy hxy
      rcases hxy with h | h
      · have h1 : (get3 matchMateTbl mi).get x = y := by
          have hx' : x = (pair28 ea).1 := congrArg Prod.fst h
          have hy' : y = (pair28 ea).2 := congrArg Prod.snd h
          rw [hx', hy']; exact hma
        exact ⟨h1, hpa_sym x y hx hy h1⟩
      · have h1 : (get3 matchMateTbl mi).get x = y := by
          have hx' : x = (pair28 eb).1 := congrArg Prod.fst h
          have hy' : y = (pair28 eb).2 := congrArg Prod.snd h
          rw [hx', hy']; exact hmb
        exact ⟨h1, hpa_sym x y hx hy h1⟩
    have hmk_sym2 : ∀ (x y : Nat) (hx : x < 8) (hy : y < 8) (e : Nat) (he : e < 28),
        (x, y) = pair28 e → s((⟨x, hx⟩ : Fin 8), (⟨y, hy⟩ : Fin 8)) = pair28Sym2 e he := by
      intro x y hx hy e he hxy
      unfold pair28Sym2
      have hx' : x = (pair28 e).1 := congrArg Prod.fst hxy
      have hy' : y = (pair28 e).2 := congrArg Prod.snd hxy
      subst hx'; subst hy'; rfl
    match t with
    | 0 =>
      have h01 := hmate_pair ba bc (by omega) (by omega) (hpair_eq.imp And.left And.left)
      have h23 := hmate_pair bd be (by omega) (by omega) (Or.symm (hpair_eq.imp And.right And.right))
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> apply Fin.ext <;>
          simp [match105, matchMate, blockEmb, hb70, fin4Match, FourCut.matchI, h01.1, h01.2, h23.1, h23.2]
      · have hp4 : FourCut.matchI.pairs = {s((0 : Fin 4), 1), s(2, 3)} := by decide
        rw [show fin4Match 0 = FourCut.matchI from rfl, hp4, image_insert, image_singleton]
        rcases hpair_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · change {s(blockEmb b hb 0, blockEmb b hb 1), s(blockEmb b hb 2, blockEmb b hb 3)} = _
          simp only [blockEmb, Function.Embedding.coeFn_mk, hb70]
          rw [hmk_sym2 _ _ _ _ ea hea hA, hmk_sym2 _ _ _ _ eb heb hB]
        · change {s(blockEmb b hb 0, blockEmb b hb 1), s(blockEmb b hb 2, blockEmb b hb 3)} = _
          simp only [blockEmb, Function.Embedding.coeFn_mk, hb70]
          rw [hmk_sym2 _ _ _ _ eb heb hA, hmk_sym2 _ _ _ _ ea hea hB, pair_comm]
    | 1 =>
      have h02 := hmate_pair ba bd (by omega) (by omega) (hpair_eq.imp And.left And.left)
      have h13 := hmate_pair bc be (by omega) (by omega) (Or.symm (hpair_eq.imp And.right And.right))
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> apply Fin.ext <;>
          simp [match105, matchMate, blockEmb, hb70, fin4Match, FourCut.matchII, h02.1, h02.2, h13.1, h13.2]
      · have hp4 : FourCut.matchII.pairs = {s((0 : Fin 4), 2), s(1, 3)} := by decide
        rw [show fin4Match 1 = FourCut.matchII from rfl, hp4, image_insert, image_singleton]
        rcases hpair_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · change {s(blockEmb b hb 0, blockEmb b hb 2), s(blockEmb b hb 1, blockEmb b hb 3)} = _
          simp only [blockEmb, Function.Embedding.coeFn_mk, hb70]
          rw [hmk_sym2 _ _ _ _ ea hea hA, hmk_sym2 _ _ _ _ eb heb hB]
        · change {s(blockEmb b hb 0, blockEmb b hb 2), s(blockEmb b hb 1, blockEmb b hb 3)} = _
          simp only [blockEmb, Function.Embedding.coeFn_mk, hb70]
          rw [hmk_sym2 _ _ _ _ eb heb hA, hmk_sym2 _ _ _ _ ea hea hB, pair_comm]
    | 2 =>
      have h03 := hmate_pair ba be (by omega) (by omega) (hpair_eq.imp And.left And.left)
      have h12 := hmate_pair bc bd (by omega) (by omega) (Or.symm (hpair_eq.imp And.right And.right))
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> apply Fin.ext <;>
          simp [match105, matchMate, blockEmb, hb70, fin4Match, FourCut.matchIII, h03.1, h03.2, h12.1, h12.2]
      · have hp4 : FourCut.matchIII.pairs = {s((0 : Fin 4), 3), s(1, 2)} := by decide
        rw [show fin4Match 2 = FourCut.matchIII from rfl, hp4, image_insert, image_singleton]
        rcases hpair_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · change {s(blockEmb b hb 0, blockEmb b hb 3), s(blockEmb b hb 1, blockEmb b hb 2)} = _
          simp only [blockEmb, Function.Embedding.coeFn_mk, hb70]
          rw [hmk_sym2 _ _ _ _ ea hea hA, hmk_sym2 _ _ _ _ eb heb hB]
        · change {s(blockEmb b hb 0, blockEmb b hb 3), s(blockEmb b hb 1, blockEmb b hb 2)} = _
          simp only [blockEmb, Function.Embedding.coeFn_mk, hb70]
          rw [hmk_sym2 _ _ _ _ eb heb hA, hmk_sym2 _ _ _ _ ea hea hB, pair_comm]
    | _ + 3 => omega
  have hlt_ep : ∀ half : Nat,
      (splitEdgePair mi sp half).1 < 28 ∧ (splitEdgePair mi sp half).2 < 28 ∧
      (get3 matchMateTbl mi).get (pair28 (splitEdgePair mi sp half).1).1 = (pair28 (splitEdgePair mi sp half).1).2 ∧
      (get3 matchMateTbl mi).get (pair28 (splitEdgePair mi sp half).2).1 = (pair28 (splitEdgePair mi sp half).2).2 := by
    intro half
    unfold splitEdgePair; rw [hme]; dsimp only []
    match sp, half with
    | 0, 0 => exact ⟨h0, h1, hm0, hm1⟩
    | 0, _ + 1 => exact ⟨h2, h3, hm2, hm3⟩
    | 1, 0 => exact ⟨h0, h2, hm0, hm2⟩
    | 1, _ + 1 => exact ⟨h1, h3, hm1, hm3⟩
    | _ + 2, 0 => exact ⟨h0, h3, hm0, hm3⟩
    | _ + 2, _ + 1 => exact ⟨h1, h2, hm1, hm2⟩
  match sp with
  | 0 =>
    rcases s0 with ⟨b1, t1, b2, t2⟩
    rcases hep0 : splitEdgePair mi 0 0 with ⟨ea, eb⟩
    rcases hep1 : splitEdgePair mi 0 1 with ⟨ec, ed⟩
    rcases hbk1 : block70 b1 with ⟨a1, c1, d1, f1⟩
    rcases hbk2 : block70 b2 with ⟨a2, c2, d2, f2⟩
    simp only [] at hsp0
    rw [hep0, hep1, hbk1, hbk2] at hsp0
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsp0
    rcases hsp0 with ⟨⟨⟨⟨⟨hb1, ht1⟩, hb2⟩, ht2⟩, hp1⟩, hp2⟩
    cases hside : (side == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt := hlt_ep 1
      exact ⟨hb2, ht2, hlt.1, hlt.2.1, hmain b2 t2 _ _ a2 c2 d2 f2 hb2 ht2 hlt.1 hlt.2.1 hbk2 hlt.2.2.1 hlt.2.2.2
        (by rw [hep1]; cases t2 with | zero => exact hp2 | succ t2' => cases t2' with | zero => exact hp2 | succ _ => exact hp2)⟩
    · simp only [↓reduceIte]
      have hlt := hlt_ep 0
      exact ⟨hb1, ht1, hlt.1, hlt.2.1, hmain b1 t1 _ _ a1 c1 d1 f1 hb1 ht1 hlt.1 hlt.2.1 hbk1 hlt.2.2.1 hlt.2.2.2
        (by rw [hep0]; cases t1 with | zero => exact hp1 | succ t1' => cases t1' with | zero => exact hp1 | succ _ => exact hp1)⟩
  | 1 =>
    rcases s1 with ⟨b1, t1, b2, t2⟩
    rcases hep0 : splitEdgePair mi 1 0 with ⟨ea, eb⟩
    rcases hep1 : splitEdgePair mi 1 1 with ⟨ec, ed⟩
    rcases hbk1 : block70 b1 with ⟨a1, c1, d1, f1⟩
    rcases hbk2 : block70 b2 with ⟨a2, c2, d2, f2⟩
    simp only [] at hsp1
    rw [hep0, hep1, hbk1, hbk2] at hsp1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsp1
    rcases hsp1 with ⟨⟨⟨⟨⟨hb1, ht1⟩, hb2⟩, ht2⟩, hp1⟩, hp2⟩
    cases hside : (side == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt := hlt_ep 1
      exact ⟨hb2, ht2, hlt.1, hlt.2.1, hmain b2 t2 _ _ a2 c2 d2 f2 hb2 ht2 hlt.1 hlt.2.1 hbk2 hlt.2.2.1 hlt.2.2.2
        (by rw [hep1]; cases t2 with | zero => exact hp2 | succ t2' => cases t2' with | zero => exact hp2 | succ _ => exact hp2)⟩
    · simp only [↓reduceIte]
      have hlt := hlt_ep 0
      exact ⟨hb1, ht1, hlt.1, hlt.2.1, hmain b1 t1 _ _ a1 c1 d1 f1 hb1 ht1 hlt.1 hlt.2.1 hbk1 hlt.2.2.1 hlt.2.2.2
        (by rw [hep0]; cases t1 with | zero => exact hp1 | succ t1' => cases t1' with | zero => exact hp1 | succ _ => exact hp1)⟩
  | sp' + 2 =>
    rcases s2 with ⟨b1, t1, b2, t2⟩
    have hep0_eq : splitEdgePair mi (sp' + 2) 0 = splitEdgePair mi 2 0 := by unfold splitEdgePair; rw [hme]; rfl
    have hep1_eq : splitEdgePair mi (sp' + 2) 1 = splitEdgePair mi 2 1 := by unfold splitEdgePair; rw [hme]; rfl
    rcases hep0 : splitEdgePair mi 2 0 with ⟨ea, eb⟩
    rcases hep1 : splitEdgePair mi 2 1 with ⟨ec, ed⟩
    rcases hbk1 : block70 b1 with ⟨a1, c1, d1, f1⟩
    rcases hbk2 : block70 b2 with ⟨a2, c2, d2, f2⟩
    simp only [] at hsp2
    rw [hep0, hep1, hbk1, hbk2] at hsp2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsp2
    rcases hsp2 with ⟨⟨⟨⟨⟨hb1, ht1⟩, hb2⟩, ht2⟩, hp1⟩, hp2⟩
    cases hside : (side == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt := hlt_ep 1
      exact ⟨hb2, ht2, hlt.1, hlt.2.1, hmain b2 t2 _ _ a2 c2 d2 f2 hb2 ht2 hlt.1 hlt.2.1 hbk2 hlt.2.2.1 hlt.2.2.2
        (by rw [hep1_eq, hep1]; cases t2 with | zero => exact hp2 | succ t2' => cases t2' with | zero => exact hp2 | succ _ => exact hp2)⟩
    · simp only [↓reduceIte]
      have hlt := hlt_ep 0
      exact ⟨hb1, ht1, hlt.1, hlt.2.1, hmain b1 t1 _ _ a1 c1 d1 f1 hb1 ht1 hlt.1 hlt.2.1 hbk1 hlt.2.2.1 hlt.2.2.2
        (by rw [hep0_eq, hep0]; cases t1 with | zero => exact hp1 | succ t1' => cases t1' with | zero => exact hp1 | succ _ => exact hp1)⟩

private lemma evalLit_splitSideLit_X {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) (mi sp side : Nat) (hmi : mi < 105) :
    let (ea, eb) := splitEdgePair mi sp (if side == 0 then 0 else 1)
    ∃ (hea : ea < 28) (heb : eb < 28) (ι : Fin 4 ↪ Fin 8) (M_L : PerfMatch 4),
      (∀ k : Fin 4, (match105 ⟨mi, hmi⟩).mate (ι k) = ι (M_L.mate k)) ∧
      M_L.pairs.image (Sym2.map ι) = {pair28Sym2 ea hea, pair28Sym2 eb heb} ∧
      ((∃ μ : PerfMatch 4, μ ≠ M_L ∧ v.twoCovX ι μ = true) →
        evalLit (toValuation v) (splitSideLit true mi sp side) = true) := by
  have hcompat := split_block_compat mi sp side hmi
  rcases hms : matchSplits mi with ⟨s0, s1, s2⟩
  rw [hms] at hcompat; dsimp only [] at hcompat
  rcases htu : (match sp with | 0 => s0 | 1 => s1 | _ => s2) with ⟨b1, t1, b2, t2⟩
  rw [htu] at hcompat; dsimp only [] at hcompat
  cases hside : (side == 0)
  · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hcompat ⊢
    obtain ⟨hb, ht, hea, heb, hmate, himg⟩ := hcompat
    refine ⟨hea, heb, blockEmb b2 hb, fin4Match t2, hmate, himg, fun hex => ?_⟩
    unfold splitSideLit; rw [hms]
    rcases sp with _ | _ | sp' <;> (simp only [] at htu ⊢; rw [htu]; simp only [hside, Bool.false_eq_true, ↓reduceIte]; rw [evalLit_posPX v hb ht, decide_eq_true_eq]; exact hex)
  · simp only [hside, ↓reduceIte] at hcompat ⊢
    obtain ⟨hb, ht, hea, heb, hmate, himg⟩ := hcompat
    refine ⟨hea, heb, blockEmb b1 hb, fin4Match t1, hmate, himg, fun hex => ?_⟩
    unfold splitSideLit; rw [hms]
    rcases sp with _ | _ | sp' <;> (simp only [] at htu ⊢; rw [htu]; simp only [hside, ↓reduceIte]; rw [evalLit_posPX v hb ht, decide_eq_true_eq]; exact hex)

private lemma evalLit_splitSideLit_Y {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) (mi sp side : Nat) (hmi : mi < 105) :
    let (ea, eb) := splitEdgePair mi sp (if side == 0 then 0 else 1)
    ∃ (hea : ea < 28) (heb : eb < 28) (ι : Fin 4 ↪ Fin 8) (M_L : PerfMatch 4),
      (∀ k : Fin 4, (match105 ⟨mi, hmi⟩).mate (ι k) = ι (M_L.mate k)) ∧
      M_L.pairs.image (Sym2.map ι) = {pair28Sym2 ea hea, pair28Sym2 eb heb} ∧
      ((∃ μ : PerfMatch 4, μ ≠ M_L ∧ v.twoCovY ι μ = true) →
        evalLit (toValuation v) (splitSideLit false mi sp side) = true) := by
  have hcompat := split_block_compat mi sp side hmi
  rcases hms : matchSplits mi with ⟨s0, s1, s2⟩
  rw [hms] at hcompat; dsimp only [] at hcompat
  rcases htu : (match sp with | 0 => s0 | 1 => s1 | _ => s2) with ⟨b1, t1, b2, t2⟩
  rw [htu] at hcompat; dsimp only [] at hcompat
  cases hside : (side == 0)
  · simp only [hside, Bool.false_eq_true, ↓reduceIte] at hcompat ⊢
    obtain ⟨hb, ht, hea, heb, hmate, himg⟩ := hcompat
    refine ⟨hea, heb, blockEmb b2 hb, fin4Match t2, hmate, himg, fun hex => ?_⟩
    unfold splitSideLit; rw [hms]
    rcases sp with _ | _ | sp' <;> (simp only [] at htu ⊢; rw [htu]; simp only [hside, Bool.false_eq_true, ↓reduceIte]; rw [evalLit_posPY v hb ht, decide_eq_true_eq]; exact hex)
  · simp only [hside, ↓reduceIte] at hcompat ⊢
    obtain ⟨hb, ht, hea, heb, hmate, himg⟩ := hcompat
    refine ⟨hea, heb, blockEmb b1 hb, fin4Match t1, hmate, himg, fun hex => ?_⟩
    unfold splitSideLit; rw [hms]
    rcases sp with _ | _ | sp' <;> (simp only [] at htu ⊢; rw [htu]; simp only [hside, Bool.false_eq_true, ↓reduceIte]; rw [evalLit_posPY v hb ht, decide_eq_true_eq]; exact hex)

private lemma xor4_pair01 (s0 s1 s2 s3 : Bool)
    (hsum : xor s0 (xor s1 (xor s2 s3)) = false) (h : xor s0 s1 = false) : xor s2 s3 = false := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp_all

private lemma xor4_pair02 (s0 s1 s2 s3 : Bool)
    (hsum : xor s0 (xor s1 (xor s2 s3)) = false) (h : xor s0 s2 = false) : xor s1 s3 = false := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp_all

private lemma xor4_pair03 (s0 s1 s2 s3 : Bool)
    (hsum : xor s0 (xor s1 (xor s2 s3)) = false) (h : xor s0 s3 = false) : xor s1 s2 = false := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp_all

private lemma tri_elim_bool (s0 s1 s2 s3 p0 p1 p2 : Bool)
    (hsum : xor s0 (xor s1 (xor s2 s3)) = false)
    (h0 : xor s0 s1 = false → p0 = true)
    (h1 : xor s0 s2 = false → p1 = true)
    (h2 : xor s0 s3 = false → p2 = true) :
    (p0 || (p1 || p2)) = true := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp_all

private lemma pair_elim_bool_same (sa sb p ua ub : Bool)
    (hp : xor sa sb = false → p = true)
    (ha : sa = true → ua = true) (hb : sb = true → ub = true) :
    (p || (ua || ub)) = true := by
  cases sa <;> cases sb <;> simp_all

private lemma xor4_swap12 (s0 s1 s2 s3 : Bool)
    (hsum : xor s0 (xor s1 (xor s2 s3)) = false) : xor s0 (xor s2 (xor s1 s3)) = false := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp_all

private lemma xor4_swap13 (s0 s1 s2 s3 : Bool)
    (hsum : xor s0 (xor s1 (xor s2 s3)) = false) : xor s0 (xor s3 (xor s1 s2)) = false := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp_all

private lemma pair_elim_bool_other (s0 s1 s2 s3 p u2 u3 : Bool)
    (hsum : xor s0 (xor s1 (xor s2 s3)) = false)
    (hp : xor s0 s1 = false → p = true)
    (h2 : s2 = true → u2 = true) (h3 : s3 = true → u3 = true) :
    (p || (u2 || u3)) = true := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp_all

/-- **Soundness of `origClause`**: for any `v : Valid448Row rx ry` and any tag producing `some cl`,
the valuation `toValuation v` satisfies `cl`. -/
theorem origClause_sound_for {kind : Criterion} {rx ry : Nat} (v : Valid448Row rx ry kind) {tag : OrigTag} {cl : List Nat}
    (allow : ∀ i, tag = .noPM i → kind = .support)
    (h : origClause rx ry tag = some cl) :
    evalClause (toValuation v) cl = true := by
  cases tag with
  | noPM mi =>
    have hk := allow mi rfl
    subst kind
    unfold origClause at h; dsimp only [] at h
    by_cases hmi : mi < 105
    · have hme_props := matchEdges_props mi hmi
      rcases hme : matchEdges mi with ⟨e0, e1, e2, e3⟩
      rw [hme] at hme_props h
      simp only [hmi, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨h0, h1, h2, h3, hm0, hm1, hm2, hm3, h01, h02, h03, h12, h13, h23⟩ := hme_props
      obtain ⟨e, heM, hue⟩ := v.extra (match105 ⟨mi, hmi⟩)
      have hcard4 : (match105 ⟨mi, hmi⟩).pairs.card = 4 :=
        PerfMatch.card_pairs (m := 4) (match105 ⟨mi, hmi⟩)
      have hsub : ({pair28Sym2 e0 h0, pair28Sym2 e1 h1,
          pair28Sym2 e2 h2, pair28Sym2 e3 h3} : Finset (Sym2 (Fin 8))) =
          (match105 ⟨mi, hmi⟩).pairs := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · rw [hcard4]
          simp [h01, h02, h03, h12, h13, h23]
      rw [← hsub] at heM
      simp only [mem_insert, mem_singleton] at heM
      simp only [evalClause, Bool.or_false, evalLit_posU v h0, evalLit_posU v h1,
        evalLit_posU v h2, evalLit_posU v h3]
      rcases heM with rfl | rfl | rfl | rfl <;> simp [hue]
    · simp [hmi] at h
  | blk b k =>
    unfold origClause at h
    by_cases hb : b < 70
    · simp only [hb, ↓reduceIte] at h
      match k with
      | 0 =>
        cases h
        simp only [evalClause, Bool.or_false,
          evalLit_negPX v hb (t := 0) (by omega), evalLit_negPX v hb (t := 1) (by omega),
          evalLit_negPY v hb (t := 2) (by omega)]
        by_contra hne
        have hf : (∃ μ, μ ≠ fin4Match 0 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 1 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 2 ∧ v.twoCovY (blockEmb b hb) μ = true) := by
          revert hne; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not]
          exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
        exact block_excl_triple v hb 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
      | 1 =>
        cases h
        simp only [evalClause, Bool.or_false,
          evalLit_negPX v hb (t := 0) (by omega), evalLit_negPY v hb (t := 1) (by omega),
          evalLit_negPX v hb (t := 2) (by omega)]
        by_contra hne
        have hf : (∃ μ, μ ≠ fin4Match 0 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 2 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 1 ∧ v.twoCovY (blockEmb b hb) μ = true) := by
          revert hne; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not]
          exact fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩
        exact block_excl_triple v hb 0 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
      | 2 =>
        cases h
        simp only [evalClause, Bool.or_false,
          evalLit_negPY v hb (t := 0) (by omega), evalLit_negPX v hb (t := 1) (by omega),
          evalLit_negPX v hb (t := 2) (by omega)]
        by_contra hne
        have hf : (∃ μ, μ ≠ fin4Match 1 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 2 ∧ v.twoCovX (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 0 ∧ v.twoCovY (blockEmb b hb) μ = true) := by
          revert hne; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not]
          exact fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩
        exact block_excl_triple v hb 1 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
      | 3 =>
        cases h
        simp only [evalClause, Bool.or_false,
          evalLit_negPY v hb (t := 0) (by omega), evalLit_negPY v hb (t := 1) (by omega),
          evalLit_negPX v hb (t := 2) (by omega)]
        by_contra hne
        have hf : (∃ μ, μ ≠ fin4Match 0 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 1 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 2 ∧ v.twoCovX (blockEmb b hb) μ = true) := by
          revert hne; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not]
          exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
        exact block_excl_triple_symm v hb 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
      | 4 =>
        cases h
        simp only [evalClause, Bool.or_false,
          evalLit_negPY v hb (t := 0) (by omega), evalLit_negPX v hb (t := 1) (by omega),
          evalLit_negPY v hb (t := 2) (by omega)]
        by_contra hne
        have hf : (∃ μ, μ ≠ fin4Match 0 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 2 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 1 ∧ v.twoCovX (blockEmb b hb) μ = true) := by
          revert hne; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not]
          exact fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩
        exact block_excl_triple_symm v hb 0 2 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
      | 5 =>
        cases h
        simp only [evalClause, Bool.or_false,
          evalLit_negPX v hb (t := 0) (by omega), evalLit_negPY v hb (t := 1) (by omega),
          evalLit_negPY v hb (t := 2) (by omega)]
        by_contra hne
        have hf : (∃ μ, μ ≠ fin4Match 1 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 2 ∧ v.twoCovY (blockEmb b hb) μ = true) ∧
            (∃ μ, μ ≠ fin4Match 0 ∧ v.twoCovX (blockEmb b hb) μ = true) := by
          revert hne; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not]
          exact fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩
        exact block_excl_triple_symm v hb 1 2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
      | _ + 6 => cases h
    · simp [hb] at h
  | triX mi c0 c1 c2 =>
    unfold origClause at h; dsimp only [] at h
    by_cases hcond : mi < 105 ∧ rowBit rx mi = true
    · rcases hcond with ⟨hmi, hrx⟩
      simp only [hmi, hrx, Bool.and_self, decide_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hme_props := matchEdges_props mi hmi
      rcases hme : matchEdges mi with ⟨e0, e1, e2, e3⟩
      rw [hme] at hme_props
      obtain ⟨h0, h1, h2, h3, hm0, hm1, hm2, hm3, h01, h02, h03, h12, h13, h23⟩ := hme_props
      have hAX : rowBit rx (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = true := by
        rw [show (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = mi from congrArg Fin.val (equivMatch105.left_inv ⟨mi, hmi⟩)]
        exact hrx
      obtain ⟨s0, s1, s2, s3, hsum, _, _, _, _, hcov⟩ :=
        v.hsideX (match105 ⟨mi, hmi⟩) hAX hm0 hm1 hm2 hm3 h01 h02 h03 h12 h13 h23
      have hsp_sat : ∀ (sp side : Nat),
          (sp = 0 → xor s0 s1 = false) → (sp = 1 → xor s0 s2 = false) → (sp ≥ 2 → xor s0 s3 = false) →
          evalLit (toValuation v) (splitSideLit true mi sp side) = true := by
        intro sp side hsp0 hsp1 hsp2
        have hlit := evalLit_splitSideLit_X v mi sp side hmi
        cases hside : (side == 0) <;> simp only [hside, Bool.false_eq_true, ↓reduceIte] at hlit
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s2 s3 ι M_L ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h23 (xor4_pair01 s0 s1 s2 s3 hsum (hsp0 rfl)) hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s3 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h13 (xor4_pair02 s0 s1 s2 s3 hsum (hsp1 rfl)) hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s2 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h12 (xor4_pair03 s0 s1 s2 s3 hsum (hsp2 (by omega))) hmate himg)
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s1 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ h01 (hsp0 rfl) hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s2 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h02 (hsp1 rfl) hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s3 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h03 (hsp2 (by omega)) hmate himg)
      simp only [evalClause, Bool.or_false]
      exact tri_elim_bool s0 s1 s2 s3 _ _ _ hsum
        (fun h => hsp_sat 0 c0 (fun _ => h) (fun h' => by omega) (fun h' => by omega))
        (fun h => hsp_sat 1 c1 (fun h' => by omega) (fun _ => h) (fun h' => by omega))
        (fun h => hsp_sat 2 c2 (fun h' => by omega) (fun h' => by omega) (fun _ => h))
    · have hf : (decide (mi < 105) && rowBit rx mi) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : mi < 105
        · right; cases hr : rowBit rx mi
          · rfl
          · exact absurd ⟨h1, hr⟩ hcond
        · exact Or.inl h1
      rw [hf] at h; cases h
  | pairX mi sp side half =>
    unfold origClause at h; dsimp only [] at h
    by_cases hcond : mi < 105 ∧ rowBit rx mi = true
    · rcases hcond with ⟨hmi, hrx⟩
      simp only [hmi, hrx, Bool.and_self, decide_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hme_props := matchEdges_props mi hmi
      rcases hme : matchEdges mi with ⟨e0, e1, e2, e3⟩
      rw [hme] at hme_props
      obtain ⟨h0, h1, h2, h3, hm0, hm1, hm2, hm3, h01, h02, h03, h12, h13, h23⟩ := hme_props
      have hAX : rowBit rx (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = true := by
        rw [show (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = mi from congrArg Fin.val (equivMatch105.left_inv ⟨mi, hmi⟩)]
        exact hrx
      obtain ⟨s0, s1, s2, s3, hsum, hu0, hu1, hu2, hu3, hcov⟩ :=
        v.hsideX (match105 ⟨mi, hmi⟩) hAX hm0 hm1 hm2 hm3 h01 h02 h03 h12 h13 h23
      have hsp_true : (match sp with | 0 => xor s0 s1 | 1 => xor s0 s2 | _ => xor s0 s3) = false →
          evalLit (toValuation v) (splitSideLit true mi sp side) = true := by
        intro hxor
        have hlit := evalLit_splitSideLit_X v mi sp side hmi
        cases hside : (side == 0) <;> simp only [hside, Bool.false_eq_true, ↓reduceIte] at hlit
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s2 s3 ι M_L ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h23 (xor4_pair01 s0 s1 s2 s3 hsum hxor) hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s3 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h13 (xor4_pair02 s0 s1 s2 s3 hsum hxor) hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s2 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h12 (xor4_pair03 s0 s1 s2 s3 hsum hxor) hmate himg)
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s1 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ h01 hxor hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s2 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h02 hxor hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s3 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h03 hxor hmate himg)
      unfold splitEdgePair; rw [hme]; dsimp only []
      match sp, half with
      | 0, 0 =>
        simp only [evalClause, Bool.or_false, evalLit_posU v h0, evalLit_posU v h1]
        exact pair_elim_bool_same s0 s1 _ _ _ hsp_true hu0 hu1
      | 0, _ + 1 =>
        simp only [evalClause, Bool.or_false, evalLit_posU v h2, evalLit_posU v h3]
        exact pair_elim_bool_other s0 s1 s2 s3 _ _ _ hsum hsp_true hu2 hu3
      | 1, 0 =>
        simp only [evalClause, Bool.or_false, evalLit_posU v h0, evalLit_posU v h2]
        exact pair_elim_bool_same s0 s2 _ _ _ hsp_true hu0 hu2
      | 1, _ + 1 =>
        simp only [evalClause, Bool.or_false, evalLit_posU v h1, evalLit_posU v h3]
        exact pair_elim_bool_other s0 s2 s1 s3 _ _ _ (xor4_swap12 s0 s1 s2 s3 hsum) hsp_true hu1 hu3
      | _ + 2, 0 =>
        simp only [evalClause, Bool.or_false, evalLit_posU v h0, evalLit_posU v h3]
        exact pair_elim_bool_same s0 s3 _ _ _ hsp_true hu0 hu3
      | _ + 2, _ + 1 =>
        simp only [evalClause, Bool.or_false, evalLit_posU v h1, evalLit_posU v h2]
        exact pair_elim_bool_other s0 s3 s1 s2 _ _ _ (xor4_swap13 s0 s1 s2 s3 hsum) hsp_true hu1 hu2
    · have hf : (decide (mi < 105) && rowBit rx mi) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : mi < 105
        · right; cases hr : rowBit rx mi
          · rfl
          · exact absurd ⟨h1, hr⟩ hcond
        · exact Or.inl h1
      rw [hf] at h; cases h
  | triY mi c0 c1 c2 =>
    unfold origClause at h; dsimp only [] at h
    by_cases hcond : mi < 105 ∧ rowBit ry mi = true
    · rcases hcond with ⟨hmi, hry⟩
      simp only [hmi, hry, Bool.and_self, decide_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hme_props := matchEdges_props mi hmi
      rcases hme : matchEdges mi with ⟨e0, e1, e2, e3⟩
      rw [hme] at hme_props
      obtain ⟨h0, h1, h2, h3, hm0, hm1, hm2, hm3, h01, h02, h03, h12, h13, h23⟩ := hme_props
      have hAY : rowBit ry (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = true := by
        rw [show (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = mi from congrArg Fin.val (equivMatch105.left_inv ⟨mi, hmi⟩)]
        exact hry
      obtain ⟨s0, s1, s2, s3, hsum, _, _, _, _, hcov⟩ :=
        v.hsideY (match105 ⟨mi, hmi⟩) hAY hm0 hm1 hm2 hm3 h01 h02 h03 h12 h13 h23
      have hsp_sat : ∀ (sp side : Nat),
          (sp = 0 → xor s0 s1 = false) → (sp = 1 → xor s0 s2 = false) → (sp ≥ 2 → xor s0 s3 = false) →
          evalLit (toValuation v) (splitSideLit false mi sp side) = true := by
        intro sp side hsp0 hsp1 hsp2
        have hlit := evalLit_splitSideLit_Y v mi sp side hmi
        cases hside : (side == 0) <;> simp only [hside, Bool.false_eq_true, ↓reduceIte] at hlit
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s2 s3 ι M_L ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h23 (xor4_pair01 s0 s1 s2 s3 hsum (hsp0 rfl)) hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s3 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h13 (xor4_pair02 s0 s1 s2 s3 hsum (hsp1 rfl)) hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s2 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h12 (xor4_pair03 s0 s1 s2 s3 hsum (hsp2 (by omega))) hmate himg)
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s1 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ h01 (hsp0 rfl) hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s2 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h02 (hsp1 rfl) hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s3 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h03 (hsp2 (by omega)) hmate himg)
      simp only [evalClause, Bool.or_false]
      exact tri_elim_bool s0 s1 s2 s3 _ _ _ hsum
        (fun h => hsp_sat 0 c0 (fun _ => h) (fun h' => by omega) (fun h' => by omega))
        (fun h => hsp_sat 1 c1 (fun h' => by omega) (fun _ => h) (fun h' => by omega))
        (fun h => hsp_sat 2 c2 (fun h' => by omega) (fun h' => by omega) (fun _ => h))
    · have hf : (decide (mi < 105) && rowBit ry mi) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : mi < 105
        · right; cases hr : rowBit ry mi
          · rfl
          · exact absurd ⟨h1, hr⟩ hcond
        · exact Or.inl h1
      rw [hf] at h; cases h
  | pairY mi sp side half =>
    unfold origClause at h; dsimp only [] at h
    by_cases hcond : mi < 105 ∧ rowBit ry mi = true
    · rcases hcond with ⟨hmi, hry⟩
      simp only [hmi, hry, Bool.and_self, decide_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hme_props := matchEdges_props mi hmi
      rcases hme : matchEdges mi with ⟨e0, e1, e2, e3⟩
      rw [hme] at hme_props
      obtain ⟨h0, h1, h2, h3, hm0, hm1, hm2, hm3, h01, h02, h03, h12, h13, h23⟩ := hme_props
      have hAY : rowBit ry (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = true := by
        rw [show (equivMatch105.symm (match105 ⟨mi, hmi⟩)).val = mi from congrArg Fin.val (equivMatch105.left_inv ⟨mi, hmi⟩)]
        exact hry
      obtain ⟨s0, s1, s2, s3, hsum, hu0, hu1, hu2, hu3, hcov⟩ :=
        v.hsideY (match105 ⟨mi, hmi⟩) hAY hm0 hm1 hm2 hm3 h01 h02 h03 h12 h13 h23
      have hsp_true : (match sp with | 0 => xor s0 s1 | 1 => xor s0 s2 | _ => xor s0 s3) = false →
          evalLit (toValuation v) (splitSideLit false mi sp side) = true := by
        intro hxor
        have hlit := evalLit_splitSideLit_Y v mi sp side hmi
        cases hside : (side == 0) <;> simp only [hside, Bool.false_eq_true, ↓reduceIte] at hlit
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s2 s3 ι M_L ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h23 (xor4_pair01 s0 s1 s2 s3 hsum hxor) hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s3 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h13 (xor4_pair02 s0 s1 s2 s3 hsum hxor) hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s1 s2 ι M_L ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h12 (xor4_pair03 s0 s1 s2 s3 hsum hxor) hmate himg)
        · unfold splitEdgePair at hlit; rw [hme] at hlit; dsimp only [] at hlit
          match sp with
          | 0 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s1 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ h01 hxor hmate himg)
          | 1 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s2 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h02 hxor hmate himg)
          | _ + 2 =>
            obtain ⟨_, _, ι, M_L, hmate, himg, hok⟩ := hlit
            exact hok (hcov _ _ s0 s3 ι M_L ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩ h03 hxor hmate himg)
      have hu0' : s0 = true → !(v.u (pair28Sym2 e0 h0)) = true := fun hs => by rw [hu0 hs]; rfl
      have hu1' : s1 = true → !(v.u (pair28Sym2 e1 h1)) = true := fun hs => by rw [hu1 hs]; rfl
      have hu2' : s2 = true → !(v.u (pair28Sym2 e2 h2)) = true := fun hs => by rw [hu2 hs]; rfl
      have hu3' : s3 = true → !(v.u (pair28Sym2 e3 h3)) = true := fun hs => by rw [hu3 hs]; rfl
      unfold splitEdgePair; rw [hme]; dsimp only []
      match sp, half with
      | 0, 0 =>
        simp only [evalClause, Bool.or_false, evalLit_negU v h0, evalLit_negU v h1]
        exact pair_elim_bool_same s0 s1 _ _ _ hsp_true hu0' hu1'
      | 0, _ + 1 =>
        simp only [evalClause, Bool.or_false, evalLit_negU v h2, evalLit_negU v h3]
        exact pair_elim_bool_other s0 s1 s2 s3 _ _ _ hsum hsp_true hu2' hu3'
      | 1, 0 =>
        simp only [evalClause, Bool.or_false, evalLit_negU v h0, evalLit_negU v h2]
        exact pair_elim_bool_same s0 s2 _ _ _ hsp_true hu0' hu2'
      | 1, _ + 1 =>
        simp only [evalClause, Bool.or_false, evalLit_negU v h1, evalLit_negU v h3]
        exact pair_elim_bool_other s0 s2 s1 s3 _ _ _ (xor4_swap12 s0 s1 s2 s3 hsum) hsp_true hu1' hu3'
      | _ + 2, 0 =>
        simp only [evalClause, Bool.or_false, evalLit_negU v h0, evalLit_negU v h3]
        exact pair_elim_bool_same s0 s3 _ _ _ hsp_true hu0' hu3'
      | _ + 2, _ + 1 =>
        simp only [evalClause, Bool.or_false, evalLit_negU v h1, evalLit_negU v h2]
        exact pair_elim_bool_other s0 s3 s1 s2 _ _ _ (xor4_swap13 s0 s1 s2 s3 hsum) hsp_true hu1' hu2'
    · have hf : (decide (mi < 105) && rowBit ry mi) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : mi < 105
        · right; cases hr : rowBit ry mi
          · rfl
          · exact absurd ⟨h1, hr⟩ hcond
        · exact Or.inl h1
      rw [hf] at h; cases h

/-- Under the matching obstruction all six original clause families apply. -/
theorem origClause_sound {rx ry : Nat} (v : Valid448Row rx ry) {tag : OrigTag} {cl : List Nat}
    (h : origClause rx ry tag = some cl) : evalClause (toValuation v) cl = true :=
  origClause_sound_for v (fun _ _ => rfl) h

/-- Extending satisfaction of the static clause database `db` across a verified chunk of original tags. -/
theorem checkOrigRange_sound {rx ry : Nat} (v : Valid448Row rx ry) {db : Oct4 (List Nat)} :
    ∀ (start : Nat) (tags : List OrigTag),
      (∀ i, i < start → evalClause (toValuation v) (get4 db i) = true) →
      checkOrigRange rx ry db start tags = true →
      ∀ i, i < start + tags.length → evalClause (toValuation v) (get4 db i) = true
  | start, [], hdb, _, i, hi => hdb i (by simpa using hi)
  | start, tag :: rest, hdb, hchk, i, hi => by
    unfold checkOrigRange at hchk
    have h1 : (origClause rx ry tag == some (get4 db start)) = true := by
      cases hh : (origClause rx ry tag == some (get4 db start)) <;> simp [hh] at hchk ⊢
    have h2 : checkOrigRange rx ry db (start + 1) rest = true := by
      rw [h1] at hchk; simpa using hchk
    have hcl : origClause rx ry tag = some (get4 db start) := by simpa using h1
    have hdb' : ∀ j, j < start + 1 → evalClause (toValuation v) (get4 db j) = true := by
      intro j hj
      by_cases hlt : j < start
      · exact hdb j hlt
      · have heq : j = start := by omega
        subst heq
        exact origClause_sound v hcl
    exact checkOrigRange_sound v (start + 1) rest hdb' h2 i
      (by simp only [List.length_cons] at hi; omega)

end EightCutCert
end Sheehan
