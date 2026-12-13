import MathProofs.DesignatedAntichainBalance.Perimeter

/-!
# General `(p, r)` Actual Poset Lower Bound and Kernel-Sound Finite Poset Witnesses

1. `actual_lower_bound_pr`: for every `p, r : ℕ` with `1 ≤ p + r`, constructs an actual finite poset
   with a designated antichain `T` of size `p + r + 1`, `HasSideCaps T p r`, and
   `¬ HasStrictBalance T` (`balance-five-actual-witness.md`).
2. Kernel-sound ideal-DP engine (`FinDAG`, `FinPoset`, `checkDPMap_sound`,
   `count_before_eq_addEdge`, `checkAllPairsImbalanced_sound`, `checkAntiAndCaps_sound`,
   `checkDisjointOmissions_sound`).
3. Sharp concrete counterexample posets: `witness_n7_k0` (18 ext), `witness_n11_k1` (154 ext),
   `witness_n15_k2` (1,374 ext), `witness_n14_pairOnly` (6,192 ext), `witness_n16_five`
   (1,605,888 ext), `witness_n17_uniform` (54,230 ext), and `witness_n21_uniform` (2,159,808 ext).
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

/-! ## Section 1: General `(p, r)` Nested-Chain Actual Poset Lower Bound -/

section GeneralNestedLowerBound

/-- Geometric tail sizes `B(M, k, j)` satisfying `B(M, k, k) = 0` and
`B(M, k, j) = M * (B(M, k, j + 1) + 1)` for `j < k`. -/
def geomTail (M k : ℕ) : ℕ → ℕ
  | j => if k ≤ j then 0 else M * (geomTail M k (j + 1) + 1)
termination_by j => k - j

lemma geomTail_ge (M k j : ℕ) (hj : k ≤ j) : geomTail M k j = 0 := by
  rw [geomTail]; simp [hj]

lemma geomTail_lt (M k j : ℕ) (hj : j < k) :
    geomTail M k j = M * (geomTail M k (j + 1) + 1) := by
  rw [geomTail]; simp [not_le.2 hj]

lemma geomTail_pos (M k j : ℕ) (hM : 1 ≤ M) (hj : j < k) : 0 < geomTail M k j := by
  rw [geomTail_lt M k j hj]; positivity

lemma geomTail_antitone (M k : ℕ) (hM : 1 ≤ M) :
    ∀ a b : ℕ, a ≤ b → geomTail M k b ≤ geomTail M k a := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step c hac ih =>
    refine le_trans ?_ ih
    by_cases hc : c < k
    · rw [geomTail_lt M k c hc]
      have : geomTail M k (c + 1) ≤ 1 * (geomTail M k (c + 1) + 1) := by omega
      exact this.trans (Nat.mul_le_mul_right _ hM)
    · rw [geomTail_ge M k (c + 1) (by omega)]; exact Nat.zero_le _

/-- Elements of the nested-chain `(p, r)` lower-bound poset with parameter `M`. -/
inductive NestedElem (p r M : ℕ) where
  | mid (i : Fin (p + r + 1))
  | low (d : Fin (geomTail M p 0))
  | high (u : Fin (geomTail M r 0))
  deriving DecidableEq

instance (p r M : ℕ) : Fintype (NestedElem p r M) :=
  Fintype.ofEquiv (Fin (p + r + 1) ⊕ Fin (geomTail M p 0) ⊕ Fin (geomTail M r 0))
    { toFun := fun s => match s with
        | .inl i => .mid i
        | .inr (.inl d) => .low d
        | .inr (.inr u) => .high u
      invFun := fun e => match e with
        | .mid i => .inl i
        | .low d => .inr (.inl d)
        | .high u => .inr (.inr u)
      left_inv := fun s => by rcases s with i | (d | u) <;> rfl
      right_inv := fun e => by rcases e with i | d | u <;> rfl }

def nestedLt (p r M : ℕ) (x y : NestedElem p r M) : Prop :=
  match x, y with
  | .low d₁, .low d₂ => d₁ < d₂
  | .high u₁, .high u₂ => u₁ < u₂
  | .low _, .high _ => True
  | .low d, .mid i => d.val < geomTail M p 0 - geomTail M p i.val
  | .mid i, .high u => geomTail M r (p + r - i.val) ≤ u.val
  | _, _ => False

def nestedLe (p r M : ℕ) (x y : NestedElem p r M) : Prop :=
  x = y ∨ nestedLt p r M x y

instance instPartialOrderNestedElem (p r M : ℕ) : PartialOrder (NestedElem p r M) where
  le := nestedLe p r M
  lt := nestedLt p r M
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · right
        match x, y, z with
        | .low _, .low _, .low _ => exact lt_trans h1 h2
        | .low _, .low _, .mid _ => exact lt_trans h1 h2
        | .low _, .low _, .high _ => trivial
        | .low _, .mid _, .high _ => trivial
        | .low _, .high _, .high _ => trivial
        | .mid _, .high _, .high _ => exact le_of_lt (lt_of_le_of_lt h1 h2)
        | .high _, .high _, .high _ => exact lt_trans h1 h2
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exfalso
        cases x <;> cases y <;> simp only [nestedLt] at h1 h2
        · exact lt_asymm h1 h2
        · exact lt_asymm h1 h2
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · cases y <;> simp only [nestedLt] at h
        · exact lt_irrefl _ h
        · exact lt_irrefl _ h
      · cases x <;> cases y <;> simp only [nestedLt] at h h2
        · exact lt_asymm h h2
        · exact lt_asymm h h2
    · rintro ⟨rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h

private def nestedHasOrd {p r M : ℕ} (π : Equiv.Perm (Fin (p + r + 1)))
    (L : LinExt (NestedElem p r M)) : Prop :=
  ∀ i j : Fin (p + r + 1), i < j → L.Before (.mid (π i)) (.mid (π j))

private def nestedLowChoice (M p : ℕ) (j : Fin p) : ℕ :=
  geomTail M p j.val - geomTail M p j.val / 2

private def nestedHighChoice (M r : ℕ) (j : Fin r) : ℕ :=
  geomTail M r j.val - geomTail M r j.val / 2

private def nestedMkKey {p r M : ℕ}
    (va : ∀ j : Fin p, Fin (nestedLowChoice M p j))
    (vb : ∀ j : Fin r, Fin (nestedHighChoice M r j))
    (x : NestedElem p r M) : ℕ ×ₗ ℕ :=
  match x with
  | .low d => toLex (2 * d.val + 1, 0)
  | .high u => toLex (2 * (geomTail M p 0 + 1 + u.val) + 1, 0)
  | .mid i =>
    if h1 : i.val < p then
      toLex (2 * (geomTail M p 0 - (geomTail M p i.val / 2 + 1 + (va ⟨i.val, h1⟩).val)), 0)
    else if h2 : i.val = p then
      toLex (2 * geomTail M p 0 + 1, 1)
    else
      toLex (2 * (geomTail M p 0 + 1 +
        (geomTail M r (p + r - i.val) / 2 + 1 + (vb ⟨p + r - i.val, by omega⟩).val)), 0)

private lemma nested_va_bounds {M p : ℕ} (hM3 : 3 ≤ M)
    (va : ∀ j : Fin p, Fin (nestedLowChoice M p j)) (a : Fin p) :
    geomTail M p (a.val + 1) < geomTail M p a.val / 2 + 1 + (va a).val ∧
    geomTail M p a.val / 2 + 1 + (va a).val ≤ geomTail M p a.val := by
  have hlt := geomTail_lt M p a.val a.isLt
  have hpos := geomTail_pos M p a.val (by omega) a.isLt
  have h3 : 3 * (geomTail M p (a.val + 1) + 1) ≤ M * (geomTail M p (a.val + 1) + 1) :=
    Nat.mul_le_mul_right _ hM3
  have h2 := (va a).isLt; dsimp only [nestedLowChoice] at h2; omega

private lemma nested_vb_bounds {M r : ℕ} (hM3 : 3 ≤ M)
    (vb : ∀ j : Fin r, Fin (nestedHighChoice M r j)) (b : Fin r) :
    geomTail M r (b.val + 1) < geomTail M r b.val / 2 + 1 + (vb b).val ∧
    geomTail M r b.val / 2 + 1 + (vb b).val ≤ geomTail M r b.val := by
  have hlt := geomTail_lt M r b.val b.isLt
  have hpos := geomTail_pos M r b.val (by omega) b.isLt
  have h3 : 3 * (geomTail M r (b.val + 1) + 1) ≤ M * (geomTail M r (b.val + 1) + 1) :=
    Nat.mul_le_mul_right _ hM3
  have h2 := (vb b).isLt; dsimp only [nestedHighChoice] at h2; omega

private lemma nestedMkKey_inj {p r M : ℕ} (hM3 : 3 ≤ M)
    (va : ∀ j : Fin p, Fin (nestedLowChoice M p j))
    (vb : ∀ j : Fin r, Fin (nestedHighChoice M r j)) :
    Function.Injective (nestedMkKey va vb) := by
  intro x y hxy
  have hB_le0 : ∀ a, geomTail M p a ≤ geomTail M p 0 :=
    fun a => geomTail_antitone M p (by omega) 0 a (Nat.zero_le _)
  have hfst := congrArg (fun q => (ofLex q).1) hxy
  have hsnd := congrArg (fun q => (ofLex q).2) hxy
  cases x with
  | low d₁ =>
    cases y with
    | low d₂ =>
      simp only [nestedMkKey, ofLex_toLex] at hfst
      exact congrArg NestedElem.low (Fin.ext (by omega))
    | high u₂ => simp only [nestedMkKey, ofLex_toLex] at hfst; have := d₁.isLt; omega
    | mid j =>
      dsimp only [nestedMkKey] at hfst hsnd
      split_ifs at hfst hsnd with h1 h2 <;> (simp only [ofLex_toLex] at hfst hsnd; omega)
  | high u₁ =>
    cases y with
    | low d₂ => simp only [nestedMkKey, ofLex_toLex] at hfst; have := d₂.isLt; omega
    | high u₂ =>
      simp only [nestedMkKey, ofLex_toLex] at hfst
      exact congrArg NestedElem.high (Fin.ext (by omega))
    | mid j =>
      dsimp only [nestedMkKey] at hfst hsnd
      split_ifs at hfst hsnd with h1 h2 <;> (simp only [ofLex_toLex] at hfst hsnd; omega)
  | mid i =>
    cases y with
    | low d₂ =>
      dsimp only [nestedMkKey] at hfst hsnd
      split_ifs at hfst hsnd with h1 h2 <;> (simp only [ofLex_toLex] at hfst hsnd; omega)
    | high u₂ =>
      dsimp only [nestedMkKey] at hfst hsnd
      split_ifs at hfst hsnd with h1 h2 <;> (simp only [ofLex_toLex] at hfst hsnd; omega)
    | mid j =>
      dsimp only [nestedMkKey] at hfst hsnd
      split_ifs at hfst hsnd with hi1 hj1 hj2 hi2 hj3 hj4 hi3 hj5
      · simp only [ofLex_toLex] at hfst
        have h1 := nested_va_bounds hM3 va ⟨i.val, hi1⟩
        have h2 := nested_va_bounds hM3 va ⟨j.val, hj1⟩
        dsimp only at h1 h2
        have h0i := hB_le0 i.val; have h0j := hB_le0 j.val
        have heq_val : geomTail M p i.val / 2 + 1 + (va ⟨i.val, hi1⟩).val =
            geomTail M p j.val / 2 + 1 + (va ⟨j.val, hj1⟩).val := by omega
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · have := geomTail_antitone M p (by omega) (i.val + 1) j.val (by omega); omega
        · exact congrArg NestedElem.mid (Fin.ext heq)
        · have := geomTail_antitone M p (by omega) (j.val + 1) i.val (by omega); omega
      · simp only [ofLex_toLex] at hsnd; omega
      · simp only [ofLex_toLex] at hfst
        have := hB_le0 i.val; have h1 := nested_va_bounds hM3 va ⟨i.val, hi1⟩
        dsimp only at h1; omega
      · simp only [ofLex_toLex] at hsnd; omega
      · exact congrArg NestedElem.mid (Fin.ext (by omega))
      · simp only [ofLex_toLex] at hsnd; omega
      · simp only [ofLex_toLex] at hfst
        have hj_lt : j.val < p := by assumption
        have := hB_le0 j.val; have h1 := nested_va_bounds hM3 va ⟨j.val, hj_lt⟩
        dsimp only at h1; omega
      · simp only [ofLex_toLex] at hsnd; omega
      · simp only [ofLex_toLex] at hfst
        have hi_lt := i.isLt; have hj_lt := j.isLt
        have h1 := nested_vb_bounds hM3 vb ⟨p + r - i.val, by omega⟩
        have h2 := nested_vb_bounds hM3 vb ⟨p + r - j.val, by omega⟩
        dsimp only at h1 h2
        have heq_val : geomTail M r (p + r - i.val) / 2 + 1 + (vb ⟨p + r - i.val, by omega⟩).val =
            geomTail M r (p + r - j.val) / 2 + 1 + (vb ⟨p + r - j.val, by omega⟩).val := by omega
        rcases lt_trichotomy (p + r - i.val) (p + r - j.val) with hlt | heq | hgt
        · have := geomTail_antitone M r (by omega) (p + r - i.val + 1) (p + r - j.val) (by omega)
          omega
        · exact congrArg NestedElem.mid (Fin.ext (by omega))
        · have := geomTail_antitone M r (by omega) (p + r - j.val + 1) (p + r - i.val) (by omega)
          omega

private lemma nestedMkKey_mono {p r M : ℕ} (hM3 : 3 ≤ M)
    (va : ∀ j : Fin p, Fin (nestedLowChoice M p j))
    (vb : ∀ j : Fin r, Fin (nestedHighChoice M r j)) :
    ∀ x y : NestedElem p r M, x < y → nestedMkKey va vb x < nestedMkKey va vb y := by
  intro x y hxy
  cases x with
  | low d =>
    cases y with
    | low d₂ => have hlt : d < d₂ := hxy; exact Prod.Lex.left _ _ (by omega)
    | high u => have hdlt := d.isLt; exact Prod.Lex.left _ _ (by omega)
    | mid i =>
      have hlt : d.val < geomTail M p 0 - geomTail M p i.val := hxy
      dsimp only [nestedMkKey]
      split_ifs with h1 h2
      · have hb := nested_va_bounds hM3 va ⟨i.val, h1⟩; dsimp only at hb
        exact Prod.Lex.left _ _ (by omega)
      · have hdlt := d.isLt; exact Prod.Lex.left _ _ (by omega)
      · have hdlt := d.isLt; exact Prod.Lex.left _ _ (by omega)
  | mid i =>
    cases y with
    | high u =>
      have hge : geomTail M r (p + r - i.val) ≤ u.val := hxy
      dsimp only [nestedMkKey]
      split_ifs with h1 h2
      · have := geomTail_antitone M p (by omega) 0 i.val (Nat.zero_le _)
        exact Prod.Lex.left _ _ (by omega)
      · exact Prod.Lex.left _ _ (by omega)
      · have hi_lt := i.isLt
        have hb := nested_vb_bounds hM3 vb ⟨p + r - i.val, by omega⟩; dsimp only at hb
        exact Prod.Lex.left _ _ (by omega)
    | low _ => simp [LT.lt, nestedLt] at hxy
    | mid _ => simp [LT.lt, nestedLt] at hxy
  | high u₁ =>
    cases y with
    | high u₂ => have hlt : u₁ < u₂ := hxy; exact Prod.Lex.left _ _ (by omega)
    | low _ => simp [LT.lt, nestedLt] at hxy
    | mid _ => simp [LT.lt, nestedLt] at hxy

private noncomputable def nestedMkExt {p r M : ℕ} (hM3 : 3 ≤ M)
    (va : ∀ j : Fin p, Fin (nestedLowChoice M p j))
    (vb : ∀ j : Fin r, Fin (nestedHighChoice M r j)) : LinExt (NestedElem p r M) :=
  linExtOfKey (nestedMkKey va vb) (nestedMkKey_inj hM3 va vb) (nestedMkKey_mono hM3 va vb)

private lemma nestedMkExt_id {p r M : ℕ} (hM3 : 3 ≤ M)
    (va : ∀ j : Fin p, Fin (nestedLowChoice M p j))
    (vb : ∀ j : Fin r, Fin (nestedHighChoice M r j)) :
    nestedHasOrd 1 (nestedMkExt hM3 va vb) := by
  intro i j hij
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  dsimp only [nestedMkExt]
  rw [linExtOfKey_before_iff]
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hB_le0 : ∀ a, geomTail M p a ≤ geomTail M p 0 :=
    fun a => geomTail_antitone M p (by omega) 0 a (Nat.zero_le _)
  dsimp only [nestedMkKey]
  split_ifs with hi1 hj1 hj2 hi2 hj3 hj4 hi3 hj5
  · have h1 := nested_va_bounds hM3 va ⟨i.val, hi1⟩
    have h2 := nested_va_bounds hM3 va ⟨j.val, hj1⟩
    dsimp only at h1 h2
    have h3 := geomTail_antitone M p (by omega) (i.val + 1) j.val (by omega)
    have h0i := hB_le0 i.val; have h0j := hB_le0 j.val
    exact Prod.Lex.left _ _ (by omega)
  · have := hB_le0 i.val; have h1 := nested_va_bounds hM3 va ⟨i.val, hi1⟩; dsimp only at h1
    exact Prod.Lex.left _ _ (by omega)
  · have := hB_le0 i.val; have h1 := nested_va_bounds hM3 va ⟨i.val, hi1⟩; dsimp only at h1
    exact Prod.Lex.left _ _ (by omega)
  · omega
  · omega
  · exact Prod.Lex.left _ _ (by omega)
  · omega
  · omega
  · have h1 := nested_vb_bounds hM3 vb ⟨p + r - i.val, by omega⟩
    have h2 := nested_vb_bounds hM3 vb ⟨p + r - j.val, by omega⟩
    dsimp only at h1 h2
    have h3 := geomTail_antitone M r (by omega) (p + r - j.val + 1) (p + r - i.val) (by omega)
    exact Prod.Lex.left _ _ (by omega)

private lemma nestedMkExt_inj {p r M : ℕ} (hM3 : 3 ≤ M) :
    Function.Injective (fun pair :
      (∀ j : Fin p, Fin (nestedLowChoice M p j)) × (∀ j : Fin r, Fin (nestedHighChoice M r j)) =>
      nestedMkExt hM3 pair.1 pair.2) := by
  classical
  have hB_le0 : ∀ a, geomTail M p a ≤ geomTail M p 0 :=
    fun a => geomTail_antitone M p (by omega) 0 a (Nat.zero_le _)
  have hC_le0 : ∀ a, geomTail M r a ≤ geomTail M r 0 :=
    fun a => geomTail_antitone M r (by omega) 0 a (Nat.zero_le _)
  intro ⟨va₁, vb₁⟩ ⟨va₂, vb₂⟩ heq
  dsimp only at heq
  have hva : va₁ = va₂ := by
    funext j
    have hcnt : ∀ (va : ∀ k : Fin p, Fin (nestedLowChoice M p k))
        (vb : ∀ k : Fin r, Fin (nestedHighChoice M r k)),
        (Finset.univ.filter fun d : Fin (geomTail M p 0) =>
            (nestedMkExt hM3 va vb).Before (.low d) (.mid ⟨j.val, by omega⟩)).card =
          geomTail M p 0 - (geomTail M p j.val / 2 + 1 + (va j).val) := by
      intro va vb
      have hlt_eq : ∀ d : Fin (geomTail M p 0),
          (nestedMkExt hM3 va vb).Before (.low d) (.mid ⟨j.val, by omega⟩) ↔
            d.val < geomTail M p 0 - (geomTail M p j.val / 2 + 1 + (va j).val) := by
        intro d
        dsimp only [nestedMkExt]
        rw [linExtOfKey_before_iff]; dsimp only [nestedMkKey]
        simp only [j.isLt, ↓reduceDIte, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, and_false,
          or_false]
        have hjeq : (⟨j.val, j.isLt⟩ : Fin p) = j := Fin.ext rfl
        rw [hjeq]; omega
      have heq_f : (Finset.univ.filter fun d : Fin (geomTail M p 0) =>
            (nestedMkExt hM3 va vb).Before (.low d) (.mid ⟨j.val, by omega⟩)) =
          (Finset.range (geomTail M p 0 - (geomTail M p j.val / 2 + 1 + (va j).val))).attach.image
            fun a => ⟨a.1, lt_of_lt_of_le (Finset.mem_range.1 a.2) (Nat.sub_le _ _)⟩ := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_eq, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hd => ⟨d.1, hd, Fin.ext rfl⟩,
               fun ⟨a, ha, hda⟩ => by have : a = d.1 := congrArg Fin.val hda; omega⟩
      rw [heq_f, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have h1 := hcnt va₁ vb₁; have h2 := hcnt va₂ vb₂
    rw [heq] at h1
    have hb1 := nested_va_bounds hM3 va₁ j; have hb2 := nested_va_bounds hM3 va₂ j
    have h0 := hB_le0 j.val
    exact Fin.ext (by omega)
  have hvb : vb₁ = vb₂ := by
    funext j
    have hcnt : ∀ (va : ∀ k : Fin p, Fin (nestedLowChoice M p k))
        (vb : ∀ k : Fin r, Fin (nestedHighChoice M r k)),
        (Finset.univ.filter fun u : Fin (geomTail M r 0) =>
            (nestedMkExt hM3 va vb).Before (.high u) (.mid ⟨p + r - j.val, by omega⟩)).card =
          geomTail M r j.val / 2 + 1 + (vb j).val := by
      intro va vb
      have hlt_eq : ∀ u : Fin (geomTail M r 0),
          (nestedMkExt hM3 va vb).Before (.high u) (.mid ⟨p + r - j.val, by omega⟩) ↔
            u.val < geomTail M r j.val / 2 + 1 + (vb j).val := by
        intro u
        dsimp only [nestedMkExt]
        rw [linExtOfKey_before_iff]; dsimp only [nestedMkKey]
        have h1 : ¬ (p + r - j.val < p) := by have := j.isLt; omega
        have h2 : ¬ (p + r - j.val = p) := by have := j.isLt; omega
        have h3 : p + r - (p + r - j.val) = j.val := by have := j.isLt; omega
        simp only [h1, h2, ↓reduceDIte, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, and_false,
          or_false]
        have hsub : (⟨p + r - (p + r - j.val), by omega⟩ : Fin r) = j := Fin.ext h3
        rw [hsub, h3]; omega
      have heq_f : (Finset.univ.filter fun u : Fin (geomTail M r 0) =>
            (nestedMkExt hM3 va vb).Before (.high u) (.mid ⟨p + r - j.val, by omega⟩)) =
          (Finset.range (geomTail M r j.val / 2 + 1 + (vb j).val)).attach.image fun a =>
            ⟨a.1, lt_of_lt_of_le (Finset.mem_range.1 a.2) (by
              have := nested_vb_bounds hM3 vb j; have := hC_le0 j.val; omega)⟩ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_eq, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hu => ⟨u.1, hu, Fin.ext rfl⟩,
               fun ⟨a, ha, hua⟩ => by have : a = u.1 := congrArg Fin.val hua; omega⟩
      rw [heq_f, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have h1 := hcnt va₁ vb₁; have h2 := hcnt va₂ vb₂
    rw [heq] at h1
    exact Fin.ext (by omega)
  exact Prod.ext hva hvb

/-- Step A of `actual_lower_bound_pr`: the target identity `T`-ordering has at least
`2^(-(p+r)) * (∏ B_j) * (∏ C_j)` linear extensions. -/
private lemma nested_idOrd_lower (p r M : ℕ) (hM3 : 3 ≤ M) :
    (∏ j : Fin p, geomTail M p j.val) * (∏ j : Fin r, geomTail M r j.val) ≤
      2 ^ (p + r) * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} := by
  classical
  have hcard_le := Nat.card_le_card_of_injective
    (fun pair :
        (∀ j : Fin p, Fin (nestedLowChoice M p j)) ×
        (∀ j : Fin r, Fin (nestedHighChoice M r j)) =>
      (⟨nestedMkExt hM3 pair.1 pair.2, nestedMkExt_id hM3 pair.1 pair.2⟩ :
        {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L}))
    (fun a b h => nestedMkExt_inj hM3 (congrArg Subtype.val h))
  rw [Nat.card_prod] at hcard_le
  conv_lhs at hcard_le =>
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin] at hcard_le
  have hmulB : (∏ j : Fin p, geomTail M p j.val) ≤ 2 ^ p * ∏ j : Fin p, nestedLowChoice M p j := by
    have h1 : (∏ j : Fin p, geomTail M p j.val) ≤ ∏ j : Fin p, (2 * nestedLowChoice M p j) :=
      Finset.prod_le_prod fun j _ => by dsimp only [nestedLowChoice]; omega
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hmulC : (∏ j : Fin r, geomTail M r j.val) ≤ 2 ^ r * ∏ j : Fin r, nestedHighChoice M r j := by
    have h1 : (∏ j : Fin r, geomTail M r j.val) ≤ ∏ j : Fin r, (2 * nestedHighChoice M r j) :=
      Finset.prod_le_prod fun j _ => by dsimp only [nestedHighChoice]; omega
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  calc (∏ j : Fin p, geomTail M p j.val) * (∏ j : Fin r, geomTail M r j.val)
      ≤ (2 ^ p * ∏ j : Fin p, nestedLowChoice M p j) *
          (2 ^ r * ∏ j : Fin r, nestedHighChoice M r j) :=
        Nat.mul_le_mul hmulB hmulC
    _ = 2 ^ (p + r) *
          ((∏ j : Fin p, nestedLowChoice M p j) * (∏ j : Fin r, nestedHighChoice M r j)) := by
        rw [pow_add]; ring
    _ ≤ 2 ^ (p + r) * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} :=
        Nat.mul_le_mul_left _ hcard_le

/-- Step B of `actual_lower_bound_pr`: every non-identity `T`-ordering `π ≠ 1` has at most
`(2^(p+r) / M) * (∏ B_j) * (∏ C_j)` linear extensions. -/
private lemma nested_nonIdOrd_upper (p r M : ℕ) (hM3 : 3 ≤ M)
    (π : Equiv.Perm (Fin (p + r + 1))) (hπne : π ≠ 1) :
    M * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd π L} ≤
      2 ^ (p + r) * ((∏ j : Fin p, geomTail M p j.val) * (∏ j : Fin r, geomTail M r j.val)) := by
  classical
  let B (j : ℕ) : ℕ := geomTail M p j
  let C (j : ℕ) : ℕ := geomTail M r j
  let jL (s : Fin p) : ℕ :=
    ((Finset.univ.filter fun a : Fin (p + r + 1) => a.val ≤ s.val).image fun a => (π a).val).max'
      (Finset.Nonempty.image ⟨⟨0, by omega⟩, by simp⟩ _)
  let jR (s : Fin r) : ℕ :=
    ((Finset.univ.filter fun a : Fin (p + r + 1) => p + r - s.val ≤ a.val).image
        fun a => p + r - (π a).val).max'
      (Finset.Nonempty.image ⟨⟨p + r, by omega⟩, by simp⟩ _)
  have hjL_ge : ∀ s : Fin p, s.val ≤ jL s := by
    intro s
    have hcard : ((Finset.univ.filter fun a : Fin (p + r + 1) => a.val ≤ s.val).image
        fun a => (π a).val).card = s.val + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => π.injective (Fin.ext h))]
      have heq : Finset.univ.filter (fun a : Fin (p + r + 1) => a.val ≤ s.val) =
          (Finset.range (s.val + 1)).attach.image fun c =>
            ⟨c.1, by have := Finset.mem_range.1 c.2; omega⟩ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun ha => ⟨a.1, by omega, Fin.ext rfl⟩,
               fun ⟨c, hc, hca⟩ => by have : c = a.1 := congrArg Fin.val hca; omega⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hsub : ((Finset.univ.filter fun a : Fin (p + r + 1) => a.val ≤ s.val).image
        fun a => (π a).val) ⊆ Finset.range (jL s + 1) := fun v hv =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' _ v hv))
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_range] at hle; omega
  have hjR_ge : ∀ s : Fin r, s.val ≤ jR s := by
    intro s
    have hcard : ((Finset.univ.filter fun a : Fin (p + r + 1) => p + r - s.val ≤ a.val).image
        fun a => p + r - (π a).val).card = s.val + 1 := by
      rw [Finset.card_image_of_injective]
      · have heq : Finset.univ.filter (fun a : Fin (p + r + 1) => p + r - s.val ≤ a.val) =
            (Finset.range (s.val + 1)).attach.image fun c =>
              ⟨p + r - s.val + c.1, by have := Finset.mem_range.1 c.2; have := s.isLt; omega⟩ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun ha => ⟨a.1 - (p + r - s.val), by have := a.isLt; have := s.isLt; omega,
                  Fin.ext (by dsimp only; omega)⟩,
                 fun ⟨c, hc, hca⟩ => by
                   have : p + r - s.val + c = a.1 := congrArg Fin.val hca; omega⟩
        rw [heq, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have : p + r - s.val + a.1 = p + r - s.val + b.1 := congrArg Fin.val hab
          exact Subtype.ext (by omega)
      · intro a b hab
        dsimp only at hab
        have ha := (π a).isLt; have hb := (π b).isLt
        exact π.injective (Fin.ext (by omega))
    have hsub : ((Finset.univ.filter fun a : Fin (p + r + 1) => p + r - s.val ≤ a.val).image
        fun a => p + r - (π a).val) ⊆ Finset.range (jR s + 1) := fun v hv =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' _ v hv))
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_range] at hle; omega
  have hstrict : (∃ s : Fin p, s.val + 1 ≤ jL s) ∨ (∃ s : Fin r, s.val + 1 ≤ jR s) := by
    by_contra hnone; push Not at hnone
    have hL_eq : ∀ s : Fin p, jL s = s.val :=
      fun s => le_antisymm (by have := hnone.1 s; omega) (hjL_ge s)
    have hR_eq : ∀ s : Fin r, jR s = s.val :=
      fun s => le_antisymm (by have := hnone.2 s; omega) (hjR_ge s)
    have hπ_low : ∀ (n : ℕ) (hn : n < p), (π ⟨n, by omega⟩).val = n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        have hle : (π ⟨n, by omega⟩).val ≤ jL ⟨n, hn⟩ := by
          dsimp only [jL]
          have hmem : (π ⟨n, by omega⟩).val ∈
              (Finset.univ.filter fun a : Fin (p + r + 1) => a.val ≤ n).image
                fun a => (π a).val :=
            Finset.mem_image.2 ⟨⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
          exact Finset.le_max' _ _ hmem
        rw [hL_eq ⟨n, hn⟩] at hle; dsimp only at hle
        by_contra hne
        have hlt : (π ⟨n, by omega⟩).val < n := by omega
        have hsame := ih (π ⟨n, by omega⟩).val hlt (by omega)
        have hpi := π.injective (Fin.ext hsame)
        have := congrArg Fin.val hpi; dsimp only at this; omega
    have hπ_high : ∀ (n : ℕ) (hn : n < r), (π ⟨p + r - n, by omega⟩).val = p + r - n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        have hle : p + r - (π ⟨p + r - n, by omega⟩).val ≤ jR ⟨n, hn⟩ := by
          dsimp only [jR]
          have hmem : p + r - (π ⟨p + r - n, by omega⟩).val ∈
              (Finset.univ.filter fun a : Fin (p + r + 1) => p + r - n ≤ a.val).image
                fun a => p + r - (π a).val :=
            Finset.mem_image.2
              ⟨⟨p + r - n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
          exact Finset.le_max' _ _ hmem
        rw [hR_eq ⟨n, hn⟩] at hle; dsimp only at hle
        have hlt_pi := (π ⟨p + r - n, by omega⟩).isLt
        by_contra hne
        have hlt : p + r - (π ⟨p + r - n, by omega⟩).val < n := by omega
        have hsame := ih (p + r - (π ⟨p + r - n, by omega⟩).val) hlt (by omega)
        have hpi := π.injective (Fin.ext (show (π ⟨p + r - (p + r - (π ⟨p + r - n, by omega⟩).val),
          by omega⟩).val = (π ⟨p + r - n, by omega⟩).val by omega))
        have := congrArg Fin.val hpi; dsimp only at this; omega
    apply hπne; ext a
    simp only [Equiv.Perm.one_apply]
    have ha_lt := a.isLt
    rcases lt_trichotomy a.val p with hlt | heq | hgt
    · have h1 := hπ_low a.val hlt
      have harg : (⟨a.val, by omega⟩ : Fin (p + r + 1)) = a := Fin.ext rfl
      simpa [harg] using h1
    · by_contra hne
      have hpa_lt := (π a).isLt
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hfix := hπ_low (π a).val (by omega)
        have hinj := π.injective (Fin.ext hfix)
        have := congrArg Fin.val hinj; dsimp only at this; omega
      · have hfix := hπ_high (p + r - (π a).val) (by omega)
        have hinj := π.injective (Fin.ext (show (π ⟨p + r - (p + r - (π a).val), by omega⟩).val =
          (π a).val by omega))
        have := congrArg Fin.val hinj; dsimp only at this; omega
    · have hfix := hπ_high (p + r - a.val) (by omega)
      have harg : (⟨p + r - (p + r - a.val), by omega⟩ : Fin (p + r + 1)) = a :=
        Fin.ext (by dsimp only; omega)
      rw [harg] at hfix; omega
  have hdAfter_le : ∀ (L : LinExt (NestedElem p r M)), nestedHasOrd π L → ∀ s : Fin p,
      (Finset.univ.filter fun d : Fin (B 0) => L.Before (.mid (π ⟨s.val, by omega⟩)) (.low d)).card
        ≤ B (jL s) := by
    intro L hord s
    have hmem_max : jL s ∈ (Finset.univ.filter fun a : Fin (p + r + 1) => a.val ≤ s.val).image
        (fun a => (π a).val) := Finset.max'_mem _ _
    obtain ⟨a, ha_filt, ha_eq⟩ := Finset.mem_image.1 hmem_max
    have has_le : a.val ≤ s.val := (Finset.mem_filter.1 ha_filt).2
    have hsub : (Finset.univ.filter fun d : Fin (B 0) =>
          L.Before (.mid (π ⟨s.val, by omega⟩)) (.low d)) ⊆
        (Finset.range (B (jL s))).attach.image fun c =>
          ⟨B 0 - B (jL s) + c.1, by
            have := Finset.mem_range.1 c.2
            have := geomTail_antitone M p (by omega) 0 (jL s) (Nat.zero_le _)
            dsimp only [B] at *; omega⟩ := by
      intro d hd
      have hlt_s : L.Before (.mid (π ⟨s.val, by omega⟩)) (.low d) := (Finset.mem_filter.1 hd).2
      have hle_a : L.1 (.mid (π a)) ≤ L.1 (.mid (π ⟨s.val, by omega⟩)) := by
        rcases Nat.eq_or_lt_of_le has_le with hEq | hLt
        · have : a = ⟨s.val, by omega⟩ := Fin.ext hEq; rw [this]
        · exact le_of_lt (hord a ⟨s.val, by omega⟩ (Fin.lt_def.2 hLt))
      have hlt_a : L.Before (.mid (π a)) (.low d) := lt_of_le_of_lt hle_a hlt_s
      have hnot_poset : ¬ (NestedElem.low d < NestedElem.mid (π a)) :=
        fun h => lt_asymm hlt_a (L.2 h)
      have hd_ge : B 0 - B (jL s) ≤ d.val := by
        change ¬ (d.val < B 0 - B (π a).val) at hnot_poset; rw [ha_eq] at hnot_poset; omega
      simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, true_and]
      exact ⟨d.val - (B 0 - B (jL s)), by have := d.isLt; omega, Fin.ext (by dsimp only; omega)⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.range (B (jL s))).attach.card := Finset.card_image_le
      _ = B (jL s) := by simp
  have huBefore_le : ∀ (L : LinExt (NestedElem p r M)), nestedHasOrd π L → ∀ s : Fin r,
      (Finset.univ.filter fun u : Fin (C 0) =>
          L.Before (.high u) (.mid (π ⟨p + r - s.val, by omega⟩))).card ≤ C (jR s) := by
    intro L hord s
    have hmem_max : jR s ∈ (Finset.univ.filter fun a : Fin (p + r + 1) =>
        p + r - s.val ≤ a.val).image (fun a => p + r - (π a).val) := Finset.max'_mem _ _
    obtain ⟨a, ha_filt, ha_eq⟩ := Finset.mem_image.1 hmem_max
    have hsa_le : p + r - s.val ≤ a.val := (Finset.mem_filter.1 ha_filt).2
    have hsub : (Finset.univ.filter fun u : Fin (C 0) =>
          L.Before (.high u) (.mid (π ⟨p + r - s.val, by omega⟩))) ⊆
        (Finset.range (C (jR s))).attach.image fun c =>
          ⟨c.1, lt_of_lt_of_le (Finset.mem_range.1 c.2)
            (geomTail_antitone M r (by omega) 0 (jR s) (Nat.zero_le _))⟩ := by
      intro u hu
      have hlt_s : L.Before (.high u) (.mid (π ⟨p + r - s.val, by omega⟩)) :=
        (Finset.mem_filter.1 hu).2
      have hle_a : L.1 (.mid (π ⟨p + r - s.val, by omega⟩)) ≤ L.1 (.mid (π a)) := by
        rcases Nat.eq_or_lt_of_le hsa_le with hEq | hLt
        · have : (⟨p + r - s.val, by omega⟩ : Fin (p + r + 1)) = a := Fin.ext hEq; rw [this]
        · exact le_of_lt (hord ⟨p + r - s.val, by omega⟩ a (Fin.lt_def.2 hLt))
      have hlt_a : L.Before (.high u) (.mid (π a)) := lt_of_lt_of_le hlt_s hle_a
      have hnot_poset : ¬ (NestedElem.mid (π a) < NestedElem.high u) :=
        fun h => lt_asymm hlt_a (L.2 h)
      have hu_lt : u.val < C (jR s) := by
        change ¬ (C (p + r - (π a).val) ≤ u.val) at hnot_poset; rw [ha_eq] at hnot_poset; omega
      simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, true_and]
      exact ⟨u.val, hu_lt, Fin.ext rfl⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.range (C (jR s))).attach.card := Finset.card_image_le
      _ = C (jR s) := by simp
  have hD_before_gep : ∀ (L : LinExt (NestedElem p r M)), nestedHasOrd π L →
      ∀ (d : Fin (B 0)) (s : Fin (p + r + 1)), p ≤ s.val → L.Before (.low d) (.mid (π s)) := by
    intro L hord d s hs
    have hex : ∃ a : Fin (p + r + 1), a.val ≤ p ∧ p ≤ (π a).val := by
      by_contra hall; push Not at hall
      have hsub : ((Finset.univ.filter fun a : Fin (p + r + 1) => a.val ≤ p).image
          fun a => (π a).val) ⊆ Finset.range p := by
        intro v hv; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_range.2 (hall a (Finset.mem_filter.1 ha).2)
      have hcard : (Finset.univ.filter fun a : Fin (p + r + 1) => a.val ≤ p).card = p + 1 := by
        have heq : Finset.univ.filter (fun a : Fin (p + r + 1) => a.val ≤ p) =
            (Finset.range (p + 1)).attach.image fun c =>
              ⟨c.1, by have := Finset.mem_range.1 c.2; omega⟩ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun ha => ⟨a.1, by omega, Fin.ext rfl⟩,
                 fun ⟨c, hc, hca⟩ => by have : c = a.1 := congrArg Fin.val hca; omega⟩
        rw [heq, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b h => π.injective (Fin.ext h)),
        hcard, Finset.card_range] at hle; omega
    obtain ⟨a, hap, hpa⟩ := hex
    have hda : NestedElem.low d < NestedElem.mid (π a) := by
      show d.val < geomTail M p 0 - geomTail M p (π a).val
      rw [geomTail_ge M p (π a).val hpa, Nat.sub_zero]; exact d.isLt
    have has : L.1 (.mid (π a)) ≤ L.1 (.mid (π s)) := by
      rcases Nat.eq_or_lt_of_le (le_trans hap hs) with hEq | hLt
      · rw [Fin.ext hEq]
      · exact le_of_lt (hord a s (Fin.lt_def.2 hLt))
    exact lt_of_lt_of_le (L.2 hda) has
  have hU_after_lep : ∀ (L : LinExt (NestedElem p r M)), nestedHasOrd π L →
      ∀ (u : Fin (C 0)) (s : Fin (p + r + 1)), s.val ≤ p → L.Before (.mid (π s)) (.high u) := by
    intro L hord u s hs
    have hex : ∃ a : Fin (p + r + 1), p ≤ a.val ∧ (π a).val ≤ p := by
      by_contra hall; push Not at hall
      have hsub : ((Finset.univ.filter fun a : Fin (p + r + 1) => p ≤ a.val).image
          fun a => (π a).val - (p + 1)) ⊆ Finset.range r := by
        intro v hv; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
        have := hall a (Finset.mem_filter.1 ha).2; have := (π a).isLt
        exact Finset.mem_range.2 (by omega)
      have hcard : (Finset.univ.filter fun a : Fin (p + r + 1) => p ≤ a.val).card = r + 1 := by
        have heq : Finset.univ.filter (fun a : Fin (p + r + 1) => p ≤ a.val) =
            (Finset.range (r + 1)).attach.image fun c =>
              ⟨p + c.1, by have := Finset.mem_range.1 c.2; omega⟩ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun ha => ⟨a.1 - p, by have := a.isLt; omega, Fin.ext (by dsimp only; omega)⟩,
                 fun ⟨c, hc, hca⟩ => by have : p + c = a.1 := congrArg Fin.val hca; omega⟩
        rw [heq, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have : p + a.1 = p + b.1 := congrArg Fin.val hab; exact Subtype.ext (by omega)
      have hinj : Set.InjOn (fun a : Fin (p + r + 1) => (π a).val - (p + 1))
          ↑(Finset.univ.filter fun a : Fin (p + r + 1) => p ≤ a.val) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' := hall a (Finset.mem_filter.1 ha).2
        have hb' := hall b (Finset.mem_filter.1 hb).2
        exact π.injective (Fin.ext (by omega))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_range] at hle; omega
    obtain ⟨a, hap, hpa⟩ := hex
    have hau : NestedElem.mid (π a) < NestedElem.high u := by
      show geomTail M r (p + r - (π a).val) ≤ u.val
      rw [geomTail_ge M r (p + r - (π a).val) (by omega)]; exact Nat.zero_le _
    have hsa : L.1 (.mid (π s)) ≤ L.1 (.mid (π a)) := by
      rcases Nat.eq_or_lt_of_le (le_trans hs hap) with hEq | hLt
      · rw [Fin.ext hEq]
      · exact le_of_lt (hord s a (Fin.lt_def.2 hLt))
    exact lt_of_le_of_lt hsa (L.2 hau)
  let enc (L : {L : LinExt (NestedElem p r M) // nestedHasOrd π L}) :
      (∀ s : Fin p, Fin (B (jL s) + 1)) × (∀ s : Fin r, Fin (C (jR s) + 1)) :=
    (fun s => ⟨(Finset.univ.filter fun d : Fin (B 0) =>
          L.1.Before (.mid (π ⟨s.val, by omega⟩)) (.low d)).card,
        Nat.lt_succ_of_le (hdAfter_le L.1 L.2 s)⟩,
     fun s => ⟨(Finset.univ.filter fun u : Fin (C 0) =>
          L.1.Before (.high u) (.mid (π ⟨p + r - s.val, by omega⟩))).card,
        Nat.lt_succ_of_le (huBefore_le L.1 L.2 s)⟩)
  have henc_inj : Function.Injective enc := by
    intro L₁ L₂ heq
    apply Subtype.ext; apply linExt_ext_of_before_iff
    have hd_iff : ∀ (s : Fin p) (d : Fin (B 0)),
        L₁.1.Before (.mid (π ⟨s.val, by omega⟩)) (.low d) ↔
        L₂.1.Before (.mid (π ⟨s.val, by omega⟩)) (.low d) := by
      intro s d
      have hcard_eq : (Finset.univ.filter fun d' : Fin (B 0) =>
            L₁.1.Before (.mid (π ⟨s.val, by omega⟩)) (.low d')).card =
          (Finset.univ.filter fun d' : Fin (B 0) =>
            L₂.1.Before (.mid (π ⟨s.val, by omega⟩)) (.low d')).card :=
        congrArg Fin.val (congrFun (congrArg Prod.fst heq) s)
      have hup : ∀ (L : LinExt (NestedElem p r M)) (z : NestedElem p r M) (d' : Fin (B 0)),
          L.Before z (.low d') ↔
            B 0 - (Finset.univ.filter fun d'' : Fin (B 0) => L.Before z (.low d'')).card ≤
              d'.val := by
        intro L z d'
        let S := Finset.univ.filter fun d'' : Fin (B 0) => L.Before z (.low d'')
        have hmono : ∀ a b : Fin (B 0), a ∈ S → a ≤ b → b ∈ S := by
          intro a b ha hab
          rcases hab.lt_or_eq with hlt | rfl
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.1 ha).2 (L.2 (show NestedElem.low a < .low b from hlt))⟩
          · exact ha
        have hS_eq : S = Finset.univ.filter fun a : Fin (B 0) => B 0 - S.card ≤ a.val := by
          by_contra hne
          have hR_card :
              (Finset.univ.filter fun a : Fin (B 0) => B 0 - S.card ≤ a.val).card = S.card := by
            have hSle : S.card ≤ B 0 := by simpa using Finset.card_le_univ S
            have he : (Finset.univ.filter fun a : Fin (B 0) => B 0 - S.card ≤ a.val) =
                (Finset.range S.card).attach.image fun c =>
                  ⟨B 0 - S.card + c.1, by have := Finset.mem_range.1 c.2; omega⟩ := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun ha => ⟨a.1 - (B 0 - S.card), by have := a.isLt; omega,
                        Fin.ext (by dsimp only; omega)⟩,
                     fun ⟨c, hc, hca⟩ => by
                       have : B 0 - S.card + c = a.1 := congrArg Fin.val hca; omega⟩
            rw [he, Finset.card_image_of_injective]
            · simp
            · intro a b hab; have : B 0 - S.card + a.1 = B 0 - S.card + b.1 := congrArg Fin.val hab
              exact Subtype.ext (by omega)
          by_cases hsub : S ⊆ Finset.univ.filter fun a : Fin (B 0) => B 0 - S.card ≤ a.val
          · exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hR_card))
          · rw [Finset.not_subset] at hsub
            obtain ⟨a, haS, haR⟩ := hsub
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at haR
            have hsub2 : (Finset.univ.filter fun b : Fin (B 0) => B 0 - S.card ≤ b.val) ⊆ S :=
              fun b hb =>
                hmono a b haS (Fin.le_def.2 (by have := (Finset.mem_filter.1 hb).2; omega))
            exact hne ((Finset.eq_of_subset_of_card_le hsub2 (le_of_eq hR_card.symm)).symm)
        have hmem : d' ∈ S ↔ d' ∈ Finset.univ.filter fun a : Fin (B 0) => B 0 - S.card ≤ a.val := by
          conv_lhs => rw [hS_eq]
        simpa [S] using hmem
      rw [hup L₁.1 _ d, hup L₂.1 _ d, hcard_eq]
    have hu_iff : ∀ (s : Fin r) (u : Fin (C 0)),
        L₁.1.Before (.high u) (.mid (π ⟨p + r - s.val, by omega⟩)) ↔
        L₂.1.Before (.high u) (.mid (π ⟨p + r - s.val, by omega⟩)) := by
      intro s u
      have hcard_eq : (Finset.univ.filter fun u' : Fin (C 0) =>
            L₁.1.Before (.high u') (.mid (π ⟨p + r - s.val, by omega⟩))).card =
          (Finset.univ.filter fun u' : Fin (C 0) =>
            L₂.1.Before (.high u') (.mid (π ⟨p + r - s.val, by omega⟩))).card :=
        congrArg Fin.val (congrFun (congrArg Prod.snd heq) s)
      have hdown : ∀ (L : LinExt (NestedElem p r M)) (z : NestedElem p r M) (u' : Fin (C 0)),
          L.Before (.high u') z ↔
            u'.val < (Finset.univ.filter fun u'' : Fin (C 0) => L.Before (.high u'') z).card := by
        intro L z u'
        let S := Finset.univ.filter fun u'' : Fin (C 0) => L.Before (.high u'') z
        have hanti : ∀ a b : Fin (C 0), b ∈ S → a ≤ b → a ∈ S := by
          intro a b hb hab
          rcases hab.lt_or_eq with hlt | rfl
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans (L.2 (show NestedElem.high a < .high b from hlt)) (Finset.mem_filter.1 hb).2⟩
          · exact hb
        have hS_eq : S = Finset.univ.filter fun a : Fin (C 0) => a.val < S.card := by
          by_contra hne
          have hR_card :
              (Finset.univ.filter fun a : Fin (C 0) => a.val < S.card).card = S.card := by
            have hSle : S.card ≤ C 0 := by simpa using Finset.card_le_univ S
            have he : (Finset.univ.filter fun a : Fin (C 0) => a.val < S.card) =
                (Finset.range S.card).attach.image fun c =>
                  ⟨c.1, lt_of_lt_of_le (Finset.mem_range.1 c.2) hSle⟩ := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun ha => ⟨a.1, ha, Fin.ext rfl⟩,
                     fun ⟨c, hc, hca⟩ => by have : c = a.1 := congrArg Fin.val hca; omega⟩
            rw [he, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          by_cases hsub : S ⊆ Finset.univ.filter fun a : Fin (C 0) => a.val < S.card
          · exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hR_card))
          · rw [Finset.not_subset] at hsub
            obtain ⟨a, haS, haR⟩ := hsub
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haR
            have hsub2 : (Finset.univ.filter fun b : Fin (C 0) => b.val < S.card) ⊆ S :=
              fun b hb =>
                hanti b a haS (Fin.le_def.2 (by have := (Finset.mem_filter.1 hb).2; omega))
            exact hne ((Finset.eq_of_subset_of_card_le hsub2 (le_of_eq hR_card.symm)).symm)
        have hmem : u' ∈ S ↔ u' ∈ Finset.univ.filter fun a : Fin (C 0) => a.val < S.card := by
          conv_lhs => rw [hS_eq]
        simpa [S] using hmem
      rw [hdown L₁.1 _ u, hdown L₂.1 _ u, hcard_eq]
    have hmid_low : ∀ (i : Fin (p + r + 1)) (d : Fin (B 0)),
        L₁.1.Before (.mid i) (.low d) ↔ L₂.1.Before (.mid i) (.low d) := by
      intro i d
      let s : Fin (p + r + 1) := π.symm i
      have hi : i = π s := (Equiv.apply_symm_apply π i).symm
      rw [hi]
      by_cases hsp : s.val < p
      · exact hd_iff ⟨s.val, hsp⟩ d
      · have h1 := hD_before_gep L₁.1 L₁.2 d s (by omega)
        have h2 := hD_before_gep L₂.1 L₂.2 d s (by omega)
        exact ⟨fun h => False.elim (lt_asymm h h1), fun h => False.elim (lt_asymm h h2)⟩
    have hhigh_mid : ∀ (u : Fin (C 0)) (i : Fin (p + r + 1)),
        L₁.1.Before (.high u) (.mid i) ↔ L₂.1.Before (.high u) (.mid i) := by
      intro u i
      let s : Fin (p + r + 1) := π.symm i
      have hi : i = π s := (Equiv.apply_symm_apply π i).symm
      rw [hi]
      by_cases hsp : s.val ≤ p
      · have h1 := hU_after_lep L₁.1 L₁.2 u s hsp
        have h2 := hU_after_lep L₂.1 L₂.2 u s hsp
        exact ⟨fun h => False.elim (lt_asymm h h1), fun h => False.elim (lt_asymm h h2)⟩
      · have hsr : p + r - s.val < r := by have := s.isLt; omega
        have heq_s : (⟨p + r - (p + r - s.val), by omega⟩ : Fin (p + r + 1)) = s :=
          Fin.ext (by dsimp only; have := s.isLt; omega)
        simpa [heq_s] using hu_iff ⟨p + r - s.val, hsr⟩ u
    have hBefore_flip : ∀ (L : LinExt (NestedElem p r M)) (x y : NestedElem p r M), x ≠ y →
        (L.Before x y ↔ ¬ L.Before y x) := fun L x y hne =>
      ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (le_of_not_gt h) (L.1.injective.ne hne)⟩
    intro x y
    cases x with
    | low d₁ =>
      cases y with
      | low d₂ =>
        have h1 : ∀ L : LinExt (NestedElem p r M), L.Before (.low d₁) (.low d₂) ↔ d₁ < d₂ := by
          intro L; constructor
          · intro h; by_contra hle; push Not at hle
            rcases hle.lt_or_eq with hlt | rfl
            · exact lt_asymm h (L.2 (show NestedElem.low d₂ < .low d₁ from hlt))
            · exact lt_irrefl _ h
          · intro h; exact L.2 (show NestedElem.low d₁ < .low d₂ from h)
        rw [h1 L₁.1, h1 L₂.1]
      | high u₂ =>
        exact ⟨fun _ => L₂.1.2 (show NestedElem.low d₁ < .high u₂ from trivial),
               fun _ => L₁.1.2 (show NestedElem.low d₁ < .high u₂ from trivial)⟩
      | mid j =>
        rw [hBefore_flip L₁.1 _ _ (by simp), hBefore_flip L₂.1 _ _ (by simp), hmid_low j d₁]
    | high u₁ =>
      cases y with
      | low d₂ =>
        have h1 := L₁.1.2 (show NestedElem.low d₂ < .high u₁ from trivial)
        have h2 := L₂.1.2 (show NestedElem.low d₂ < .high u₁ from trivial)
        exact ⟨fun h => False.elim (lt_asymm h h1), fun h => False.elim (lt_asymm h h2)⟩
      | high u₂ =>
        have h1 : ∀ L : LinExt (NestedElem p r M), L.Before (.high u₁) (.high u₂) ↔ u₁ < u₂ := by
          intro L; constructor
          · intro h; by_contra hle; push Not at hle
            rcases hle.lt_or_eq with hlt | rfl
            · exact lt_asymm h (L.2 (show NestedElem.high u₂ < .high u₁ from hlt))
            · exact lt_irrefl _ h
          · intro h; exact L.2 (show NestedElem.high u₁ < .high u₂ from h)
        rw [h1 L₁.1, h1 L₂.1]
      | mid j => exact hhigh_mid u₁ j
    | mid i =>
      cases y with
      | low d₂ => exact hmid_low i d₂
      | high u₂ =>
        rw [hBefore_flip L₁.1 _ _ (by simp), hBefore_flip L₂.1 _ _ (by simp), hhigh_mid u₂ i]
      | mid j =>
        have h1 : ∀ (L : {L : LinExt (NestedElem p r M) // nestedHasOrd π L}),
            L.1.Before (.mid i) (.mid j) ↔ π.symm i < π.symm j := by
          intro L; constructor
          · intro h; by_contra hle; push Not at hle
            rcases hle.lt_or_eq with hlt | heq
            · have h2 := L.2 (π.symm j) (π.symm i) hlt
              simp only [Equiv.apply_symm_apply] at h2; exact lt_asymm h h2
            · have : i = j := π.symm.injective heq.symm; subst this; exact lt_irrefl _ h
          · intro h; simpa using L.2 (π.symm i) (π.symm j) h
        rw [h1 L₁, h1 L₂]
  have hcard_le := Nat.card_le_card_of_injective enc henc_inj
  rw [Nat.card_prod] at hcard_le
  conv_rhs at hcard_le =>
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin] at hcard_le
  have hB_step : ∀ s : Fin p, B (jL s) + 1 ≤ 2 * B s.val := by
    intro s
    have h1 : B (jL s) ≤ B s.val := geomTail_antitone M p (by omega) s.val (jL s) (hjL_ge s)
    have h2 : 1 ≤ B s.val := geomTail_pos M p s.val (by omega) s.isLt
    omega
  have hC_step : ∀ s : Fin r, C (jR s) + 1 ≤ 2 * C s.val := by
    intro s
    have h1 : C (jR s) ≤ C s.val := geomTail_antitone M r (by omega) s.val (jR s) (hjR_ge s)
    have h2 : 1 ≤ C s.val := geomTail_pos M r s.val (by omega) s.isLt
    omega
  have hB_strict : ∀ s : Fin p, s.val + 1 ≤ jL s → M * (B (jL s) + 1) ≤ B s.val := by
    intro s hs
    have h1 : B (jL s) ≤ B (s.val + 1) := geomTail_antitone M p (by omega) _ _ hs
    have h2 : B s.val = M * (B (s.val + 1) + 1) := geomTail_lt M p s.val s.isLt
    rw [h2]; exact Nat.mul_le_mul_left M (by omega)
  have hC_strict : ∀ s : Fin r, s.val + 1 ≤ jR s → M * (C (jR s) + 1) ≤ C s.val := by
    intro s hs
    have h1 : C (jR s) ≤ C (s.val + 1) := geomTail_antitone M r (by omega) _ _ hs
    have h2 : C s.val = M * (C (s.val + 1) + 1) := geomTail_lt M r s.val s.isLt
    rw [h2]; exact Nat.mul_le_mul_left M (by omega)
  have hprod_bound : M * ((∏ s : Fin p, (B (jL s) + 1)) * (∏ s : Fin r, (C (jR s) + 1))) ≤
      2 ^ (p + r) * ((∏ s : Fin p, B s.val) * (∏ s : Fin r, C s.val)) := by
    rcases hstrict with ⟨s₀, hs₀⟩ | ⟨s₀, hs₀⟩
    · have hB_mul : M * (∏ s : Fin p, (B (jL s) + 1)) ≤ 2 ^ p * ∏ s : Fin p, B s.val := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ (fun s : Fin p => B s.val) (Finset.mem_univ s₀),
          ← mul_assoc]
        have hrest : (∏ s ∈ Finset.univ.erase s₀, (B (jL s) + 1)) ≤
            ∏ s ∈ Finset.univ.erase s₀, (2 * B s.val) :=
          Finset.prod_le_prod fun s _ => hB_step s
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin] at hrest
        have hpow : 2 ^ (p - 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        calc M * (B (jL s₀) + 1) * ∏ s ∈ Finset.univ.erase s₀, (B (jL s) + 1)
            ≤ B s₀.val * (2 ^ (p - 1) * ∏ s ∈ Finset.univ.erase s₀, B s.val) :=
              Nat.mul_le_mul (hB_strict s₀ hs₀) hrest
          _ = 2 ^ (p - 1) * (B s₀.val * ∏ s ∈ Finset.univ.erase s₀, B s.val) := by ring
          _ ≤ 2 ^ p * (B s₀.val * ∏ s ∈ Finset.univ.erase s₀, B s.val) :=
              Nat.mul_le_mul_right _ hpow
      have hC_mul : (∏ s : Fin r, (C (jR s) + 1)) ≤ 2 ^ r * ∏ s : Fin r, C s.val := by
        have h1 : (∏ s : Fin r, (C (jR s) + 1)) ≤ ∏ s : Fin r, (2 * C s.val) :=
          Finset.prod_le_prod fun s _ => hC_step s
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      calc M * ((∏ s : Fin p, (B (jL s) + 1)) * (∏ s : Fin r, (C (jR s) + 1)))
          = (M * ∏ s : Fin p, (B (jL s) + 1)) * (∏ s : Fin r, (C (jR s) + 1)) := by ring
        _ ≤ (2 ^ p * ∏ s : Fin p, B s.val) * (2 ^ r * ∏ s : Fin r, C s.val) :=
            Nat.mul_le_mul hB_mul hC_mul
        _ = 2 ^ (p + r) * ((∏ s : Fin p, B s.val) * (∏ s : Fin r, C s.val)) := by
            rw [pow_add]; ring
    · have hC_mul : M * (∏ s : Fin r, (C (jR s) + 1)) ≤ 2 ^ r * ∏ s : Fin r, C s.val := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
          ← Finset.mul_prod_erase Finset.univ (fun s : Fin r => C s.val) (Finset.mem_univ s₀),
          ← mul_assoc]
        have hrest : (∏ s ∈ Finset.univ.erase s₀, (C (jR s) + 1)) ≤
            ∏ s ∈ Finset.univ.erase s₀, (2 * C s.val) :=
          Finset.prod_le_prod fun s _ => hC_step s
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin] at hrest
        have hpow : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        calc M * (C (jR s₀) + 1) * ∏ s ∈ Finset.univ.erase s₀, (C (jR s) + 1)
            ≤ C s₀.val * (2 ^ (r - 1) * ∏ s ∈ Finset.univ.erase s₀, C s.val) :=
              Nat.mul_le_mul (hC_strict s₀ hs₀) hrest
          _ = 2 ^ (r - 1) * (C s₀.val * ∏ s ∈ Finset.univ.erase s₀, C s.val) := by ring
          _ ≤ 2 ^ r * (C s₀.val * ∏ s ∈ Finset.univ.erase s₀, C s.val) :=
              Nat.mul_le_mul_right _ hpow
      have hB_mul : (∏ s : Fin p, (B (jL s) + 1)) ≤ 2 ^ p * ∏ s : Fin p, B s.val := by
        have h1 : (∏ s : Fin p, (B (jL s) + 1)) ≤ ∏ s : Fin p, (2 * B s.val) :=
          Finset.prod_le_prod fun s _ => hB_step s
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      calc M * ((∏ s : Fin p, (B (jL s) + 1)) * (∏ s : Fin r, (C (jR s) + 1)))
          = (∏ s : Fin p, (B (jL s) + 1)) * (M * ∏ s : Fin r, (C (jR s) + 1)) := by ring
        _ ≤ (2 ^ p * ∏ s : Fin p, B s.val) * (2 ^ r * ∏ s : Fin r, C s.val) :=
            Nat.mul_le_mul hB_mul hC_mul
        _ = 2 ^ (p + r) * ((∏ s : Fin p, B s.val) * (∏ s : Fin r, C s.val)) := by
            rw [pow_add]; ring
  exact (Nat.mul_le_mul_left M hcard_le).trans hprod_bound

/-- **General `(p, r)` Actual Poset Lower Bound** (`balance-five-actual-witness.md`):
for all `p, r : ℕ` with `1 ≤ p + r`, there exists an actual finite poset with a designated
antichain `T` of size `p + r + 1` satisfying `HasSideCaps T p r` and `¬ HasStrictBalance T`. -/
theorem actual_lower_bound_pr (p r : ℕ) (_hpr : 1 ≤ p + r) :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      IsDesignatedAntichain T ∧ HasSideCaps T p r ∧ T.card = p + r + 1 ∧
      ¬ HasStrictBalance T := by
  classical
  let k := p + r
  let t := k + 1
  generalize hM_def : 2 * (t.factorial * 2 ^ (2 * k)) + 4 = M
  have hM3 : 3 ≤ M := by omega
  have h2M : 2 * (t.factorial * 2 ^ (2 * k)) < M := by omega
  let T : Finset (NestedElem p r M) := Finset.univ.image NestedElem.mid
  have hT_card : T.card = p + r + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  have hT_anti : IsDesignatedAntichain T := by
    intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨?_, ?_⟩
    · rintro (h | hlt); exact hne h; simp [nestedLt] at hlt
    · rintro (h | hlt); exact hne h.symm; simp [nestedLt] at hlt
  have hT_caps : HasSideCaps T p r := by
    constructor
    · intro x hx
      have hxD : ∃ d : Fin (geomTail M p 0), x = NestedElem.low d := by
        obtain ⟨hxnot, y, hyT, hxy⟩ := mem_lowerDist.1 hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hyT
        cases x with
        | mid _ => exact False.elim (hxnot (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        | low d => exact ⟨d, rfl⟩
        | high _ => simp [LT.lt, nestedLt] at hxy
      obtain ⟨d, rfl⟩ := hxD
      have hsub : omissionSet T (NestedElem.low d) ⊆
          (Finset.univ.filter fun i : Fin (p + r + 1) => i.val < p).image NestedElem.mid := by
        intro z hz
        rcases Finset.mem_filter.1 hz with ⟨hzT, hnot1, _⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hzT
        refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        by_contra hge; push Not at hge
        apply hnot1; right
        show d.val < geomTail M p 0 - geomTail M p i.val
        rw [geomTail_ge M p i.val hge, Nat.sub_zero]; exact d.isLt
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)] at hcard_le
      have hfilt : (Finset.univ.filter fun i : Fin (p + r + 1) => i.val < p).card = p := by
        have heq : Finset.univ.filter (fun i : Fin (p + r + 1) => i.val < p) =
            (Finset.range p).attach.image fun a =>
              ⟨a.1, by have := Finset.mem_range.1 a.2; omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.1, hi, Fin.ext rfl⟩,
                 fun ⟨a, ha, hia⟩ => by have : a = i.1 := congrArg Fin.val hia; omega⟩
        rw [heq, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      omega
    · intro x hx
      have hxU : ∃ u : Fin (geomTail M r 0), x = NestedElem.high u := by
        obtain ⟨hxnot, y, hyT, hxy⟩ := mem_upperDist.1 hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hyT
        cases x with
        | mid _ => exact False.elim (hxnot (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        | low _ => simp [LT.lt, nestedLt] at hxy
        | high u => exact ⟨u, rfl⟩
      obtain ⟨u, rfl⟩ := hxU
      have hsub : omissionSet T (NestedElem.high u) ⊆
          (Finset.univ.filter fun i : Fin (p + r + 1) => p < i.val).image NestedElem.mid := by
        intro z hz
        rcases Finset.mem_filter.1 hz with ⟨hzT, _, hnot2⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hzT
        refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        by_contra hle; push Not at hle
        apply hnot2; right
        show geomTail M r (p + r - i.val) ≤ u.val
        rw [geomTail_ge M r (p + r - i.val) (by omega)]; exact Nat.zero_le _
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)] at hcard_le
      have hfilt : (Finset.univ.filter fun i : Fin (p + r + 1) => p < i.val).card = r := by
        have heq : Finset.univ.filter (fun i : Fin (p + r + 1) => p < i.val) =
            (Finset.range r).attach.image fun a =>
              ⟨p + 1 + a.1, by have := Finset.mem_range.1 a.2; omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.1 - (p + 1), by have := i.isLt; omega,
                    Fin.ext (by dsimp only; omega)⟩,
                 fun ⟨a, ha, hia⟩ => by have : p + 1 + a = i.1 := congrArg Fin.val hia; omega⟩
        rw [heq, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have : p + 1 + a.1 = p + 1 + b.1 := congrArg Fin.val hab; exact Subtype.ext (by omega)
      omega
  let Pprod : ℕ := (∏ j : Fin p, geomTail M p j.val) * (∏ j : Fin r, geomTail M r j.val)
  have hPprod_pos : 0 < Pprod :=
    Nat.mul_pos
      (Finset.prod_pos fun j _ => geomTail_pos M p j.val (by omega) j.isLt)
      (Finset.prod_pos fun j _ => geomTail_pos M r j.val (by omega) j.isLt)
  have hId_lower : Pprod ≤ 2 ^ k * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} :=
    nested_idOrd_lower p r M hM3
  let _ : Fintype (LinExt (NestedElem p r M)) := Fintype.ofFinite _
  have hcover : ∀ L : LinExt (NestedElem p r M),
      ∃ π : Equiv.Perm (Fin (p + r + 1)), nestedHasOrd π L := by
    intro L
    let img := (Finset.univ : Finset (Fin (p + r + 1))).image fun i => L.1 (.mid i)
    have hcard : img.card = p + r + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := L.1.injective h; cases this; rfl), Finset.card_univ, Fintype.card_fin]
    let emb : Fin (p + r + 1) ↪o Fin (Fintype.card (NestedElem p r M)) := img.orderEmbOfFin hcard
    have hsurj : ∀ s : Fin (p + r + 1), ∃ i : Fin (p + r + 1), L.1 (.mid i) = emb s := by
      intro s
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem img hcard s)
      exact ⟨i, hi⟩
    let f (s : Fin (p + r + 1)) : Fin (p + r + 1) := Classical.choose (hsurj s)
    have hf_spec : ∀ s, L.1 (.mid (f s)) = emb s := fun s => Classical.choose_spec (hsurj s)
    have hf_inj : Function.Injective f := fun a b hab =>
      emb.injective (by rw [← hf_spec a, ← hf_spec b, hab])
    let π : Equiv.Perm (Fin (p + r + 1)) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, rfl⟩)
    refine ⟨π, fun i j hij => ?_⟩
    show L.1 (.mid (f i)) < L.1 (.mid (f j))
    rw [hf_spec, hf_spec]; exact emb.lt_iff_lt.2 hij
  have hnonId_sum :
      M * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L} ≤
        t.factorial * (2 ^ k * Pprod) := by
    have hsub_le : Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L} ≤
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p + r + 1)))).erase 1,
          Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd π L} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsub : (Finset.univ.filter fun L : LinExt (NestedElem p r M) => ¬ nestedHasOrd 1 L) ⊆
          ((Finset.univ : Finset (Equiv.Perm (Fin (p + r + 1)))).erase 1).biUnion
            (fun π =>
              Finset.univ.filter fun L : LinExt (NestedElem p r M) => nestedHasOrd π L) := by
        intro L hL
        have hnotId := (Finset.mem_filter.1 hL).2
        obtain ⟨π, hπ⟩ := hcover L
        have hπne : π ≠ 1 := by rintro rfl; exact hnotId hπ
        exact Finset.mem_biUnion.2 ⟨π, Finset.mem_erase.2 ⟨hπne, Finset.mem_univ _⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hπ⟩⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ = _ := Finset.sum_congr rfl fun π _ => by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc M * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L}
        ≤ M * ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p + r + 1)))).erase 1,
            Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd π L} :=
          Nat.mul_le_mul_left M hsub_le
      _ = ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p + r + 1)))).erase 1,
            M * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd π L} := Finset.mul_sum _ _ _
      _ ≤ ∑ _π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p + r + 1)))).erase 1,
            (2 ^ k * Pprod) :=
          Finset.sum_le_sum fun π hπ => nested_nonIdOrd_upper p r M hM3 π (Finset.mem_erase.1 hπ).1
      _ = ((Finset.univ : Finset (Equiv.Perm (Fin (p + r + 1)))).erase 1).card *
            (2 ^ k * Pprod) := by simp
      _ ≤ t.factorial * (2 ^ k * Pprod) := by
          apply Nat.mul_le_mul_right
          calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin (p + r + 1)))).card :=
                Finset.card_erase_le
            _ = t.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hId_gt : 2 * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L} <
      Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} := by
    have hId_pos : 0 < Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} := by
      by_contra h0; push Not at h0
      have h0' : Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} = 0 := by omega
      rw [h0', mul_zero] at hId_lower; omega
    have hchain : M * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L} ≤
        (t.factorial * 2 ^ (2 * k)) *
          Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} := by
      calc M * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L}
          ≤ t.factorial * (2 ^ k * Pprod) := hnonId_sum
        _ ≤ t.factorial * (2 ^ k *
              (2 ^ k * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L})) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hId_lower)
        _ = (t.factorial * 2 ^ (2 * k)) *
              Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} := by
            rw [two_mul, pow_add]; ring
    have hmul : M * (2 * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L}) <
        M * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} := by
      calc M * (2 * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L})
          = 2 * (M * Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L}) := by ring
        _ ≤ 2 * ((t.factorial * 2 ^ (2 * k)) *
              Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L}) :=
            Nat.mul_le_mul_left 2 hchain
        _ = (2 * (t.factorial * 2 ^ (2 * k))) *
              Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} := by
            ring
        _ < M * Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} :=
            Nat.mul_lt_mul_of_pos_right h2M hId_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have htot_split :
      Nat.card (LinExt (NestedElem p r M)) =
        Nat.card {L : LinExt (NestedElem p r M) // nestedHasOrd 1 L} +
        Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L} := by
    let _ : Fintype (LinExt (NestedElem p r M)) := Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hunion : ((Finset.univ : Finset (LinExt (NestedElem p r M))).filter (nestedHasOrd 1)) ∪
        ((Finset.univ : Finset (LinExt (NestedElem p r M))).filter fun L => ¬ nestedHasOrd 1 L) =
        Finset.univ := by
      ext L; simp [em]
    have hdisj : Disjoint
        ((Finset.univ : Finset (LinExt (NestedElem p r M))).filter (nestedHasOrd 1))
        ((Finset.univ : Finset (LinExt (NestedElem p r M))).filter fun L => ¬ nestedHasOrd 1 L) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  refine ⟨NestedElem p r M, inferInstance, inferInstance, T, hT_anti, hT_caps, hT_card, ?_⟩
  rintro ⟨a, ha, b, hb, hne, h1, h2⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
  have hij_ne : i ≠ j := fun h => hne (by rw [h])
  have hnot_bal : ∀ u v : Fin (p + r + 1), u < v →
      prob (fun L : LinExt (NestedElem p r M) => L.Before (.mid v) (.mid u)) < (1 : ℝ) / 3 := by
    intro u v huv
    have hle_cnt : Nat.card {L : LinExt (NestedElem p r M) // L.Before (.mid v) (.mid u)} ≤
        Nat.card {L : LinExt (NestedElem p r M) // ¬ nestedHasOrd 1 L} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card fun L hL => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
      intro hid; exact lt_asymm hL (by simpa [LinExt.Before] using hid u v huv)
    have hlt3 : 3 * Nat.card {L : LinExt (NestedElem p r M) // L.Before (.mid v) (.mid u)} <
        Nat.card (LinExt (NestedElem p r M)) := by omega
    have htot_pos : (0 : ℝ) < Nat.card (LinExt (NestedElem p r M)) := by
      exact_mod_cast card_linExt_pos (α := NestedElem p r M)
    have hlt3_r : 3 * (Nat.card {L : LinExt (NestedElem p r M) // L.Before (.mid v) (.mid u)} : ℝ) <
        (Nat.card (LinExt (NestedElem p r M)) : ℝ) := by exact_mod_cast hlt3
    unfold prob; rw [div_lt_iff₀ htot_pos]; linarith
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · linarith [hnot_bal i j hlt]
  · linarith [hnot_bal j i hgt]

end GeneralNestedLowerBound

/-! ## Section 2: Kernel-Sound Ideal-DP Engine on `Fin n` (Pure Kernel Primitives) -/

section VerifiedIdealDP

/-- Fast kernel-primitive bit test `(m / 2^i) % 2 == 1` (avoids well-founded `Nat.bitwise`). -/
@[inline] def bitOf (m i : ℕ) : Bool := (m / 2 ^ i) % 2 == 1

lemma bitOf_eq_testBit (m i : ℕ) : bitOf m i = m.testBit i := by
  simp [bitOf, Nat.testBit, Nat.shiftRight_eq_div_pow]

/-- Strict finite poset on `Fin n` given by an explicit boolean strict order relation `rel i j`. -/
structure FinDAG (n : ℕ) where
  rel : Fin n → Fin n → Bool
  irrefl : ∀ i : Fin n, rel i i = false
  trans : ∀ i j k : Fin n, rel i j = true → rel j k = true → rel i k = true

/-- Wrapper type carrying the `PartialOrder` induced by a `FinDAG n`. -/
@[ext]
structure FinPoset {n : ℕ} (P : FinDAG n) where
  val : Fin n
  deriving DecidableEq

instance {n : ℕ} (P : FinDAG n) : Fintype (FinPoset P) :=
  Fintype.ofEquiv (Fin n)
    { toFun := FinPoset.mk, invFun := FinPoset.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance {n : ℕ} (P : FinDAG n) : PartialOrder (FinPoset P) where
  le x y := x = y ∨ P.rel x.val y.val = true
  lt x y := P.rel x.val y.val = true
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (P.trans x.val y.val z.val h1 h2)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exfalso
        have := P.trans x.val y.val x.val h1 h2
        rw [P.irrefl] at this; exact Bool.false_ne_true this
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · rw [P.irrefl] at h; exact Bool.false_ne_true h
      · have := P.trans x.val y.val x.val h h2
        rw [P.irrefl] at this; exact Bool.false_ne_true this
    · rintro ⟨rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h

/-- Subtype of `FinPoset P` restricted to elements with bit set in mask `m`. -/
abbrev IdealSub {n : ℕ} (P : FinDAG n) (m : ℕ) :=
  {x : FinPoset P // bitOf m x.val.val = true}

/-- Fixed-depth LSB-first binary trie map `ℕ → ℕ` (depth ≤ `n ≤ 21`, zero recursion-depth risk!). -/
inductive BitTrie where
  | empty
  | leaf (v : ℕ)
  | branch (zero one : BitTrie)

def BitTrie.get? : ℕ → BitTrie → ℕ → Option ℕ
  | _, .empty, _ => none
  | 0, .leaf v, 0 => some v
  | 0, .leaf _, _ => none
  | d + 1, .branch l r, m =>
    if m % 2 == 0 then l.get? d (m / 2) else r.get? d (m / 2)
  | _, _, _ => none

def BitTrie.allAux (p : ℕ → ℕ → Bool) : ℕ → BitTrie → ℕ → ℕ → Bool
  | _, .empty, _, _ => true
  | 0, .leaf v, acc, _ => p acc v
  | d + 1, .branch l r, acc, mult =>
    l.allAux p d acc (2 * mult) && r.allAux p d (acc + mult) (2 * mult)
  | _, _, _, _ => false

theorem BitTrie.allAux_get? {p : ℕ → ℕ → Bool} :
    ∀ (d : ℕ) (t : BitTrie) (acc mult m v : ℕ),
      t.allAux p d acc mult = true →
      t.get? d m = some v →
      p (acc + mult * m) v = true := by
  intro d
  induction d with
  | zero =>
    intro t acc mult m v hall hget
    cases t <;> cases m <;> simp [BitTrie.get?, BitTrie.allAux] at hget hall ⊢
    rcases hget with rfl; exact hall
  | succ d ih =>
    intro t acc mult m v hall hget
    cases t with
    | empty => cases hget
    | leaf _ => cases hget
    | branch l r =>
      simp only [BitTrie.allAux, Bool.and_eq_true] at hall
      simp only [BitTrie.get?] at hget
      by_cases hm : m % 2 = 0
      · have hbm : (m % 2 == 0) = true := beq_iff_eq.2 hm
        simp only [hbm, ↓reduceIte] at hget
        have h1 := ih l acc (2 * mult) (m / 2) v hall.1 hget
        have hm2 : 2 * (m / 2) = m := by omega
        have heq : acc + 2 * mult * (m / 2) = acc + mult * m := by
          calc acc + 2 * mult * (m / 2) = acc + mult * (2 * (m / 2)) := by ring
            _ = acc + mult * m := by rw [hm2]
        rwa [heq] at h1
      · have hbm : (m % 2 == 0) = false := beq_false_of_ne hm
        simp only [hbm, Bool.false_eq_true, ↓reduceIte] at hget
        have h1 := ih r (acc + mult) (2 * mult) (m / 2) v hall.2 hget
        have hm2 : 2 * (m / 2) + 1 = m := by omega
        have heq : acc + mult + 2 * mult * (m / 2) = acc + mult * m := by
          calc acc + mult + 2 * mult * (m / 2) = acc + mult * (2 * (m / 2) + 1) := by ring
            _ = acc + mult * m := by rw [hm2]
        rwa [heq] at h1

theorem BitTrie.all_get? {n : ℕ} {t : BitTrie} {p : ℕ → ℕ → Bool}
    (hall : t.allAux p n 0 1 = true) {m v : ℕ} (hget : t.get? n m = some v) :
    p m v = true := by
  simpa using BitTrie.allAux_get? n t 0 1 m v hall hget

def isMaxInMask {n : ℕ} (rel : Fin n → Fin n → Bool) (m : ℕ) (i : Fin n) : Bool :=
  bitOf m i.val && (List.finRange n).all fun j => !(bitOf m j.val) || !(rel i j)

def sumMaxPreds {n : ℕ} (rel : Fin n → Fin n → Bool) (t : BitTrie) (m : ℕ) : Option ℕ :=
  (List.finRange n).foldl (fun acc i =>
    match acc with
    | none => none
    | some s =>
      if isMaxInMask rel m i then
        match t.get? n (m - 2 ^ i.val) with
        | none => none
        | some v => some (s + v)
      else some s) (some 0)

def checkDPMap {n : ℕ} (rel : Fin n → Fin n → Bool) (t : BitTrie) (expected : ℕ) : Bool :=
  (t.allAux (fun m c =>
    if m == 0 then c == 1
    else
      match sumMaxPreds rel t m with
      | none => false
      | some s => s == c) n 0 1) &&
  (t.get? n (2 ^ n - 1) == some expected)

private lemma bitOf_sub_pow2 (m i j : ℕ) (hi : bitOf m i = true) :
    bitOf (m - 2 ^ i) j = (decide (j ≠ i) && bitOf m j) := by
  have hi1 : (m / 2 ^ i) % 2 = 1 := beq_iff_eq.1 hi
  have hpos_div : 0 < m / 2 ^ i := Nat.pos_of_ne_zero fun h => by rw [h] at hi1; simp at hi1
  have hge_pow : 2 ^ i ≤ m := by
    have h := Nat.mul_le_mul_right (2 ^ i) hpos_div
    have hdiv := Nat.div_mul_le_self m (2 ^ i)
    omega
  unfold bitOf
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hne : j ≠ i := hlt.ne
    rw [decide_eq_true hne, Bool.true_and]
    have hpow_eq : 2 ^ i = 2 ^ (i - j) * 2 ^ j := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hlt.le]
    have heven : 2 ^ (i - j) % 2 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i - j by omega)
      rw [hk, pow_add, pow_one, Nat.mul_mod_right]
    have hdiv_sub : (m - 2 ^ i) / 2 ^ j = m / 2 ^ j - 2 ^ (i - j) := by
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      have h1 : 2 ^ (i - j) ≤ m / 2 ^ j := by
        rw [Nat.le_div_iff_mul_le hpos, ← hpow_eq]; exact hge_pow
      symm; rw [Nat.sub_eq_iff_eq_add h1]
      have h2 : (m - 2 ^ i + 2 ^ (i - j) * 2 ^ j) / 2 ^ j = (m - 2 ^ i) / 2 ^ j + 2 ^ (i - j) :=
        Nat.add_mul_div_right _ _ hpos
      rw [← h2, ← hpow_eq, Nat.sub_add_cancel hge_pow]
    have hle_div : 2 ^ (i - j) ≤ m / 2 ^ j := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos j), ← hpow_eq]; exact hge_pow
    rw [hdiv_sub]; congr 1; omega
  · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
    have hdiv_sub : (m - 2 ^ j) / 2 ^ j = m / 2 ^ j - 1 := by
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      have h1 : 1 ≤ m / 2 ^ j := hpos_div
      symm; rw [Nat.sub_eq_iff_eq_add h1]
      have h2 : (m - 2 ^ j + 1 * 2 ^ j) / 2 ^ j = (m - 2 ^ j) / 2 ^ j + 1 :=
        Nat.add_mul_div_right _ _ hpos
      rw [← h2, one_mul, Nat.sub_add_cancel hge_pow]
    rw [hdiv_sub]; exact beq_false_of_ne (by omega)
  · have hne : j ≠ i := hgt.ne'
    rw [decide_eq_true hne, Bool.true_and]
    have hmod_ge : 2 ^ i ≤ m % 2 ^ j := by
      have hpow_eq : 2 ^ j = 2 ^ (j - i) * 2 ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hgt.le]
      have hdm : m = (m / 2 ^ j) * 2 ^ j + m % 2 ^ j := by
        rw [mul_comm]; exact (Nat.div_add_mod m (2 ^ j)).symm
      have hdiv_m : m / 2 ^ i = (m / 2 ^ j) * 2 ^ (j - i) + (m % 2 ^ j) / 2 ^ i := by
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        conv_lhs => rw [hdm, hpow_eq, ← mul_assoc, add_comm]
        rw [Nat.add_mul_div_right _ _ hpos, add_comm, ← hpow_eq]
      have heven : 2 ^ (j - i) % 2 = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j - i by omega)
        rw [hk, pow_add, pow_one, Nat.mul_mod_right]
      have hrem_pos : 0 < (m % 2 ^ j) / 2 ^ i := by
        have hev : ((m / 2 ^ j) * 2 ^ (j - i)) % 2 = 0 := by
          rw [Nat.mul_mod, heven, mul_zero, Nat.zero_mod]
        have hmod1 : ((m % 2 ^ j) / 2 ^ i) % 2 = 1 := by
          have h := hi1
          rw [hdiv_m, Nat.add_mod, hev, zero_add, Nat.mod_mod] at h
          exact h
        exact Nat.pos_of_ne_zero fun h => by rw [h] at hmod1; simp at hmod1
      have h1 := Nat.mul_le_mul_right (2 ^ i) hrem_pos
      have h2 := Nat.div_mul_le_self (m % 2 ^ j) (2 ^ i)
      omega
    have hdiv_eq : (m - 2 ^ i) / 2 ^ j = m / 2 ^ j := by
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hdm : m = m % 2 ^ j + (m / 2 ^ j) * 2 ^ j := by
        rw [add_comm, mul_comm]; exact (Nat.div_add_mod m (2 ^ j)).symm
      have hsub : m - 2 ^ i = (m % 2 ^ j - 2 ^ i) + (m / 2 ^ j) * 2 ^ j := by omega
      have hlt_rem : m % 2 ^ j - 2 ^ i < 2 ^ j :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt m hpos)
      rw [hsub, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt_rem, zero_add]
    rw [hdiv_eq]

private lemma foldl_sumMaxPreds {n : ℕ} (rel : Fin n → Fin n → Bool) (t : BitTrie) (m : ℕ)
    (l : List (Fin n)) (init res : ℕ)
    (h : l.foldl (fun acc i =>
      match acc with
      | none => none
      | some s =>
        if isMaxInMask rel m i then
          match t.get? n (m - 2 ^ i.val) with
          | none => none
          | some v => some (s + v)
        else some s) (some init) = some res) :
    (∀ i ∈ l, isMaxInMask rel m i = true → ∃ v, t.get? n (m - 2 ^ i.val) = some v) ∧
    res = init + (l.map fun i =>
      if isMaxInMask rel m i then (t.get? n (m - 2 ^ i.val)).getD 0 else 0).sum := by
  induction l generalizing init with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro _ hm; cases hm
    · simp at h ⊢; exact h.symm
  | cons a rest ih =>
    simp only [List.foldl_cons] at h
    by_cases hmax : isMaxInMask rel m a = true
    · simp only [hmax, ↓reduceIte] at h
      cases hget : t.get? n (m - 2 ^ a.val) with
      | none =>
        rw [hget] at h
        have hnone : ∀ l' : List (Fin n),
            l'.foldl (fun acc i =>
              match acc with
              | none => none
              | some s =>
                if isMaxInMask rel m i then
                  match t.get? n (m - 2 ^ i.val) with
                  | none => none
                  | some v => some (s + v)
                else some s) none = none := by
          intro l'; induction l' with | nil => rfl | cons _ _ ih' => exact ih'
        rw [hnone] at h; cases h
      | some v =>
        rw [hget] at h
        obtain ⟨hrest_get, hrest_sum⟩ := ih (init + v) h
        refine ⟨?_, ?_⟩
        · intro i hi hmi
          rcases List.mem_cons.1 hi with rfl | hmem
          · exact ⟨v, hget⟩
          · exact hrest_get i hmem hmi
        · simp only [List.map_cons, List.sum_cons, hmax, ↓reduceIte, hget, Option.getD_some]
          omega
    · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hrest_get, hrest_sum⟩ := ih init h
      refine ⟨?_, ?_⟩
      · intro i hi hmi
        rcases List.mem_cons.1 hi with rfl | hmem
        · exact False.elim (hmax hmi)
        · exact hrest_get i hmem hmi
      · simp only [List.map_cons, List.sum_cons, hmax, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hrest_sum

/-- **Universal Soundness of Ideal-DP Certificates against `Nat.card (LinExt (FinPoset P))`**. -/
theorem checkDPMap_sound {n : ℕ} (P : FinDAG n) (t : BitTrie) (expected : ℕ)
    (hok : checkDPMap P.rel t expected = true) :
    Nat.card (LinExt (FinPoset P)) = expected := by
  classical
  simp only [checkDPMap, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hall, htop⟩ := hok
  let maskSet (m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => bitOf m i.val = true
  have hmain : ∀ k : ℕ, ∀ m c : ℕ, m < 2 ^ n → (maskSet m).card = k →
      t.get? n m = some c → Nat.card (LinExt (IdealSub P m)) = c := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m c hm_lt hcard hget
      have hprop := BitTrie.all_get? hall hget
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, beq_iff_eq] at hprop
        subst hprop
        have hempty : IsEmpty (IdealSub P 0) :=
          ⟨fun x => by have := x.2; rw [bitOf_eq_testBit] at this; simp at this⟩
        have hcard0 : Fintype.card (IdealSub P 0) = 0 := @Fintype.card_eq_zero _ _ hempty
        have hemptyFin : IsEmpty (Fin (Fintype.card (IdealSub P 0))) :=
          ⟨fun x => by have := x.isLt; omega⟩
        have huniq : Unique (LinExt (IdealSub P 0)) :=
          { default := ⟨@Equiv.equivOfIsEmpty _ _ hempty hemptyFin,
              fun x _ _ => IsEmpty.elim hempty x⟩
            uniq := fun L => by
              apply Subtype.ext; apply Equiv.ext; intro x; exact IsEmpty.elim hempty x }
        exact Nat.card_unique
      · simp only [hm0, ↓reduceIte] at hprop
        cases hsum : sumMaxPreds P.rel t m with
        | none => rw [hsum] at hprop; cases hprop
        | some s =>
          rw [hsum, beq_iff_eq] at hprop
          subst hprop
          obtain ⟨hpreds_get, hs_eq⟩ := foldl_sumMaxPreds P.rel t m (List.finRange n) 0 s hsum
          have hk_eq : Fintype.card (IdealSub P m) = k := by
            rw [← hcard, ← Fintype.card_coe (maskSet m)]
            refine Fintype.card_of_bijective (f := fun x : IdealSub P m =>
                (⟨x.1.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩ : maskSet m)) ?_
            exact ⟨fun a b h => Subtype.ext (FinPoset.ext (congrArg Subtype.val h)),
                   fun y => ⟨⟨⟨y.1⟩, (Finset.mem_filter.1 y.2).2⟩, Subtype.ext rfl⟩⟩
          have hk_pos : 0 < k := by
            let j := Nat.log 2 m
            have hj_lt : j < n := Nat.log_lt_of_lt_pow hm0 hm_lt
            have hlow : 2 ^ j ≤ m := Nat.pow_log_le_self 2 hm0
            have hhigh : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
            have hdiv1 : m / 2 ^ j = 1 := by
              have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
              have hge1 : 1 ≤ m / 2 ^ j := (Nat.le_div_iff_mul_le hpos).2 (by simpa using hlow)
              have hlt2 : m / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by
                rw [pow_succ'] at hhigh; linarith)
              omega
            have hbit : bitOf m j = true := by unfold bitOf; rw [hdiv1]; rfl
            have hmem : (⟨j, hj_lt⟩ : Fin n) ∈ maskSet m :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hbit⟩
            rw [← hcard]; exact Finset.card_pos.2 ⟨_, hmem⟩
          let lastIdx (L : LinExt (IdealSub P m)) : Fin n :=
            (L.1.symm ⟨Fintype.card (IdealSub P m) - 1, by omega⟩).1.val
          have hlast_max : ∀ L : LinExt (IdealSub P m), isMaxInMask P.rel m (lastIdx L) = true := by
            intro L
            let topX : IdealSub P m := L.1.symm ⟨Fintype.card (IdealSub P m) - 1, by omega⟩
            simp only [isMaxInMask, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true']
            refine ⟨topX.2, fun j _ => ?_⟩
            by_cases hjm : bitOf m j.val = true
            · right
              by_contra hlt
              have hlt' : P.rel topX.1.val j = true := by
                dsimp only [lastIdx] at hlt
                exact Bool.eq_true_of_not_eq_false hlt
              let y : IdealSub P m := ⟨⟨j⟩, hjm⟩
              have hxy : topX < y := hlt'
              have hLlt := L.2 hxy
              have htop_val : (L.1 topX).val = Fintype.card (IdealSub P m) - 1 := by simp [topX]
              have hy_lt := (L.1 y).isLt; omega
            · left; cases hb : bitOf m j.val <;> simp_all
          have hfiber_card : ∀ i : Fin n, isMaxInMask P.rel m i = true →
              Nat.card {L : LinExt (IdealSub P m) // lastIdx L = i} =
                Nat.card (LinExt (IdealSub P (m - 2 ^ i.val))) := by
            intro i hmi
            have hmi' := hmi
            simp only [isMaxInMask, Bool.and_eq_true] at hmi'
            have hi_bit : bitOf m i.val = true := hmi'.1
            have hbit_sub : ∀ x : FinPoset P,
                bitOf (m - 2 ^ i.val) x.val.val = true ↔
                  x.val ≠ i ∧ bitOf m x.val.val = true := by
              intro x
              rw [bitOf_sub_pow2 m i.val x.val.val hi_bit, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨fun ⟨h1, h2⟩ => ⟨fun heq => h1 (congrArg Fin.val heq), h2⟩,
                     fun ⟨h1, h2⟩ => ⟨fun heq => h1 (Fin.ext heq), h2⟩⟩
            have hcard_sub : Fintype.card (IdealSub P (m - 2 ^ i.val)) + 1 =
                Fintype.card (IdealSub P m) := by
              have h1 : Fintype.card (IdealSub P (m - 2 ^ i.val)) =
                  (maskSet (m - 2 ^ i.val)).card := by
                rw [← Fintype.card_coe (maskSet (m - 2 ^ i.val))]
                refine Fintype.card_of_bijective (f := fun x : IdealSub P (m - 2 ^ i.val) =>
                  (⟨x.1.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩ :
                    maskSet (m - 2 ^ i.val))) ?_
                exact ⟨fun a b h => Subtype.ext (FinPoset.ext (congrArg Subtype.val h)),
                       fun y => ⟨⟨⟨y.1⟩, (Finset.mem_filter.1 y.2).2⟩, Subtype.ext rfl⟩⟩
              have h2 : maskSet (m - 2 ^ i.val) = (maskSet m).erase i := by
                ext j; simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase]
                exact hbit_sub ⟨j⟩
              have hi_mem : i ∈ maskSet m := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi_bit⟩
              rw [h1, h2, Finset.card_erase_of_mem hi_mem, hcard, hk_eq]; omega
            let e : {L : LinExt (IdealSub P m) // lastIdx L = i} ≃
                LinExt (IdealSub P (m - 2 ^ i.val)) :=
              { toFun := fun L => by
                  have hlast_eq : L.1.1 ⟨⟨i⟩, hi_bit⟩ =
                      ⟨Fintype.card (IdealSub P m) - 1, by omega⟩ := by
                    have h1 : (L.1.1.symm ⟨Fintype.card (IdealSub P m) - 1, by omega⟩) =
                        ⟨⟨i⟩, hi_bit⟩ := Subtype.ext (FinPoset.ext L.2)
                    rw [← h1, Equiv.apply_symm_apply]
                  let f (x : IdealSub P (m - 2 ^ i.val)) :
                      Fin (Fintype.card (IdealSub P (m - 2 ^ i.val))) :=
                    ⟨(L.1.1 ⟨x.1, (hbit_sub x.1).1 x.2 |>.2⟩).val, by
                      have hne : (⟨x.1, (hbit_sub x.1).1 x.2 |>.2⟩ : IdealSub P m) ≠
                          ⟨⟨i⟩, hi_bit⟩ := fun h =>
                        ((hbit_sub x.1).1 x.2).1 (congrArg (fun z : IdealSub P m => z.1.val) h)
                      have hval_ne : (L.1.1 ⟨x.1, (hbit_sub x.1).1 x.2 |>.2⟩).val ≠
                          Fintype.card (IdealSub P m) - 1 := fun h =>
                        hne (L.1.1.injective (hlast_eq ▸ Fin.ext h))
                      have hlt := (L.1.1 ⟨x.1, (hbit_sub x.1).1 x.2 |>.2⟩).isLt
                      omega⟩
                  have hf_inj : Function.Injective f := fun a b hab => by
                    dsimp only [f] at hab
                    have hval : (L.1.1 ⟨a.1, (hbit_sub a.1).1 a.2 |>.2⟩).val =
                        (L.1.1 ⟨b.1, (hbit_sub b.1).1 b.2 |>.2⟩).val := by
                      simpa using congrArg Fin.val hab
                    have hinj := L.1.1.injective (Fin.ext hval)
                    exact Subtype.ext (congrArg (Subtype.val : IdealSub P m → FinPoset P) hinj)
                  refine ⟨Equiv.ofBijective f
                    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by simp⟩), ?_⟩
                  intro a b hab
                  exact L.1.2 (show (⟨a.1, (hbit_sub a.1).1 a.2 |>.2⟩ : IdealSub P m) <
                    ⟨b.1, (hbit_sub b.1).1 b.2 |>.2⟩ from hab)
                invFun := fun L' => by
                  let g (x : IdealSub P m) : Fin (Fintype.card (IdealSub P m)) :=
                    if hx : x.1.val = i then ⟨Fintype.card (IdealSub P m) - 1, by omega⟩
                    else ⟨(L'.1 ⟨x.1, (hbit_sub x.1).2 ⟨hx, x.2⟩⟩).val, by
                      have := (L'.1 ⟨x.1, (hbit_sub x.1).2 ⟨hx, x.2⟩⟩).isLt; omega⟩
                  have hg_inj : Function.Injective g := by
                    intro a b hab; dsimp only [g] at hab
                    split_ifs at hab with ha hb hb2
                    · exact Subtype.ext (FinPoset.ext (ha.trans hb.symm))
                    · have hval := congrArg Fin.val hab; dsimp only at hval
                      have := (L'.1 ⟨b.1, (hbit_sub b.1).2 ⟨hb, b.2⟩⟩).isLt; omega
                    · have hval := congrArg Fin.val hab; dsimp only at hval
                      have := (L'.1 ⟨a.1, (hbit_sub a.1).2 ⟨ha, a.2⟩⟩).isLt; omega
                    · have hval : (L'.1 ⟨a.1, (hbit_sub a.1).2 ⟨ha, a.2⟩⟩).val =
                          (L'.1 ⟨b.1, (hbit_sub b.1).2 ⟨hb2, b.2⟩⟩).val := by
                        simpa using congrArg Fin.val hab
                      have hinj := L'.1.injective (Fin.ext hval)
                      exact Subtype.ext
                        (congrArg (Subtype.val : IdealSub P (m - 2 ^ i.val) → FinPoset P) hinj)
                  have hg_mono : ∀ a b : IdealSub P m, a < b → g a < g b := by
                    intro a b hab; dsimp only [g]
                    split_ifs with ha hb hb2
                    · exfalso
                      have heq : a = b := Subtype.ext (FinPoset.ext (ha.trans hb.symm))
                      exact lt_irrefl _ (heq ▸ hab)
                    · exfalso
                      have hall_m := List.all_eq_true.1 hmi'.2 b.1.val (List.mem_finRange b.1.val)
                      have h1 : P.rel i b.1.val = true := ha ▸ hab
                      simp [b.2, h1] at hall_m
                    · have := (L'.1 ⟨a.1, (hbit_sub a.1).2 ⟨ha, a.2⟩⟩).isLt
                      exact Fin.lt_def.2 (by dsimp only; omega)
                    · exact Fin.lt_def.2 (L'.2 (show (⟨a.1, (hbit_sub a.1).2 ⟨ha, a.2⟩⟩ :
                        IdealSub P (m - 2 ^ i.val)) < ⟨b.1, (hbit_sub b.1).2 ⟨hb2, b.2⟩⟩ from hab))
                  let Lfull : LinExt (IdealSub P m) :=
                    ⟨Equiv.ofBijective g
                      ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp⟩), hg_mono⟩
                  refine ⟨Lfull, ?_⟩
                  have htop_eq : Lfull.1 ⟨⟨i⟩, hi_bit⟩ =
                      ⟨Fintype.card (IdealSub P m) - 1, by omega⟩ := by
                    change g ⟨⟨i⟩, hi_bit⟩ = _; simp [g]
                  have hsymm := (Equiv.symm_apply_eq Lfull.1).2 htop_eq.symm
                  exact congrArg (fun z : IdealSub P m => z.1.val) hsymm
                left_inv := fun L => by
                  apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
                  dsimp only
                  simp only [Equiv.ofBijective_apply]
                  split_ifs with hx
                  · have h1 : L.1.1.symm ⟨Fintype.card (IdealSub P m) - 1, by omega⟩ = x :=
                      Subtype.ext (FinPoset.ext (L.2.trans hx.symm))
                    have h2 := congrArg L.1.1 h1; rw [Equiv.apply_symm_apply] at h2
                    exact congrArg Fin.val h2
                  · rfl
                right_inv := fun L' => by
                  apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
                  have hne : x.1.val ≠ i := ((hbit_sub x.1).1 x.2).1
                  dsimp only
                  simp only [Equiv.ofBijective_apply, hne, ↓reduceDIte] }
            exact Nat.card_congr e
          let _ : Fintype (LinExt (IdealSub P m)) := Fintype.ofFinite _
          have hpart : Nat.card (LinExt (IdealSub P m)) =
              ∑ i : Fin n, if isMaxInMask P.rel m i then
                Nat.card (LinExt (IdealSub P (m - 2 ^ i.val))) else 0 := by
            rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
            have hfilt_eq : (Finset.univ : Finset (LinExt (IdealSub P m))) =
                Finset.univ.filter (fun L => lastIdx L ∈ (Finset.univ : Finset (Fin n))) := by
              ext L; simp
            rw [hfilt_eq, ← Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
              (t := (Finset.univ : Finset (Fin n))) (g := lastIdx)]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hmi : isMaxInMask P.rel m i = true
            · simp only [hmi, ↓reduceIte]
              rw [← hfiber_card i hmi, Nat.card_eq_fintype_card, Fintype.card_subtype]
            · simp only [hmi, Bool.false_eq_true, ↓reduceIte]
              exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun L _ hLi =>
                hmi (hLi ▸ hlast_max L))
          rw [hpart, hs_eq, zero_add, ← Fin.sum_univ_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hmi : isMaxInMask P.rel m i = true
          · simp only [hmi, ↓reduceIte]
            obtain ⟨v, hv⟩ := hpreds_get i (List.mem_finRange i) hmi
            rw [hv, Option.getD_some]
            have hi_bit : bitOf m i.val = true := by
              simp only [isMaxInMask, Bool.and_eq_true] at hmi; exact hmi.1
            have hsub_lt : m - 2 ^ i.val < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) hm_lt
            have hsub_card : (maskSet (m - 2 ^ i.val)).card = k - 1 := by
              have h2 : maskSet (m - 2 ^ i.val) = (maskSet m).erase i := by
                ext j; simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase]
                rw [bitOf_sub_pow2 m i.val j.val hi_bit, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨fun ⟨h1, h2⟩ => ⟨fun heq => h1 (congrArg Fin.val heq), h2⟩,
                       fun ⟨h1, h2⟩ => ⟨fun heq => h1 (Fin.ext heq), h2⟩⟩
              have hi_mem : i ∈ maskSet m := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi_bit⟩
              rw [h2, Finset.card_erase_of_mem hi_mem, hcard]
            exact ih (k - 1) (by omega) (m - 2 ^ i.val) v hsub_lt hsub_card hv
          · simp [hmi]
  have hfull_lt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have hfull_bit : ∀ i : Fin n, bitOf (2 ^ n - 1) i.val = true := by
    intro i; rw [bitOf_eq_testBit, Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
  have hfull_card : (maskSet (2 ^ n - 1)).card = n := by
    have heq : maskSet (2 ^ n - 1) = Finset.univ := by ext i; simp [maskSet, hfull_bit i]
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have hsub_eq := hmain n (2 ^ n - 1) expected hfull_lt hfull_card htop
  let iso : IdealSub P (2 ^ n - 1) ≃ FinPoset P :=
    { toFun := Subtype.val, invFun := fun x => ⟨x, hfull_bit x.val⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hce : Fintype.card (IdealSub P (2 ^ n - 1)) = Fintype.card (FinPoset P) :=
    Fintype.card_congr iso
  have hcard_iso : Nat.card (LinExt (FinPoset P)) =
      Nat.card (LinExt (IdealSub P (2 ^ n - 1))) :=
    Nat.card_congr
      { toFun := fun L => ⟨iso.trans L.1 |>.trans (finCongr hce.symm), fun a b hab => by
          change (L.1 (iso a)).val < (L.1 (iso b)).val; exact L.2 hab⟩
        invFun := fun L => ⟨iso.symm.trans L.1 |>.trans (finCongr hce), fun a b hab => by
          change (L.1 (iso.symm a)).val < (L.1 (iso.symm b)).val; exact L.2 hab⟩
        left_inv := fun L => by apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; rfl
        right_inv := fun L => by apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; rfl }
  rw [hcard_iso, hsub_eq]

/-- Adding a single forced order `a < b` (transitively closed!) to a boolean relation `rel`. -/
def addEdgeRel {n : ℕ} (rel : Fin n → Fin n → Bool) (a b x y : Fin n) : Bool :=
  rel x y || ((x == a || rel x a) && (y == b || rel b y))

theorem count_before_eq_addEdge {n : ℕ} (P P' : FinDAG n) (a b : Fin n)
    (hP' : P'.rel = addEdgeRel P.rel a b) :
    Nat.card {L : LinExt (FinPoset P) // L.Before ⟨a⟩ ⟨b⟩} = Nat.card (LinExt (FinPoset P')) := by
  have hrel : ∀ x y : Fin n, P'.rel x y = true ↔
      P.rel x y = true ∨ ((x = a ∨ P.rel x a = true) ∧ (y = b ∨ P.rel b y = true)) := by
    intro x y; rw [hP']
    simp [addEdgeRel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  let equivTy : FinPoset P ≃ FinPoset P' :=
    { toFun := fun x => ⟨x.val⟩, invFun := fun x => ⟨x.val⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hcard_eq : Fintype.card (FinPoset P) = Fintype.card (FinPoset P') :=
    Fintype.card_congr equivTy
  refine Nat.card_congr
    { toFun := fun L =>
        ⟨equivTy.symm.trans L.1.1 |>.trans (finCongr hcard_eq), fun x y hxy => by
          change (L.1.1 ⟨x.val⟩).val < (L.1.1 ⟨y.val⟩).val
          rcases (hrel x.val y.val).1 hxy with hPxy | ⟨hx, hy⟩
          · exact L.1.2 hPxy
          · have h1 : L.1.1 ⟨x.val⟩ ≤ L.1.1 ⟨a⟩ := by
              rcases hx with rfl | hxa; exact le_rfl; exact le_of_lt (L.1.2 hxa)
            have h2 : L.1.1 ⟨b⟩ ≤ L.1.1 ⟨y.val⟩ := by
              rcases hy with rfl | hby; exact le_rfl; exact le_of_lt (L.1.2 hby)
            exact lt_of_le_of_lt h1 (lt_of_lt_of_le L.2 h2)⟩
      invFun := fun L' =>
        ⟨⟨equivTy.trans L'.1 |>.trans (finCongr hcard_eq.symm), fun x y hxy => by
          change (L'.1 ⟨x.val⟩).val < (L'.1 ⟨y.val⟩).val
          exact L'.2 ((hrel x.val y.val).2 (Or.inl hxy))⟩, by
          change (L'.1 ⟨a⟩).val < (L'.1 ⟨b⟩).val
          exact L'.2 ((hrel a b).2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; rfl
      right_inv := fun L' => by apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext; rfl }

/-- Depth-`n` `BitTrie` ideal-DP builder (max recursion depth `≤ n ≤ 21`; soundness rests 100% on
`checkDPMap_sound`!). -/
def BitTrie.insertAdd : ℕ → BitTrie → ℕ → ℕ → BitTrie
  | 0, .leaf v, _, dv => .leaf (v + dv)
  | 0, _, _, dv => .leaf dv
  | d + 1, .empty, m, dv =>
    if m % 2 == 0 then .branch (BitTrie.insertAdd d .empty (m / 2) dv) .empty
    else .branch .empty (BitTrie.insertAdd d .empty (m / 2) dv)
  | d + 1, .branch l r, m, dv =>
    if m % 2 == 0 then .branch (l.insertAdd d (m / 2) dv) r
    else .branch l (r.insertAdd d (m / 2) dv)
  | _, t, _, _ => t

def BitTrie.merge : ℕ → BitTrie → BitTrie → BitTrie
  | _, .empty, t => t
  | _, t, .empty => t
  | 0, .leaf v1, .leaf v2 => .leaf (v1 + v2)
  | d + 1, .branch l1 r1, .branch l2 r2 =>
    .branch (l1.merge d l2) (r1.merge d r2)
  | _, t1, _ => t1

def BitTrie.expandLayer {n : ℕ} (rel : Fin n → Fin n → Bool) :
    ℕ → BitTrie → ℕ → ℕ → BitTrie
  | _, .empty, _, _ => .empty
  | 0, .leaf c, m, _ =>
    (List.finRange n).foldl (fun acc2 i =>
      if !(bitOf m i.val) && ((List.finRange n).all fun j => !(rel j i) || bitOf m j.val) then
        acc2.insertAdd n (m + 2 ^ i.val) c
      else acc2) .empty
  | d + 1, .branch l r, acc, mult =>
    (l.expandLayer rel d acc (2 * mult)).merge n
      (r.expandLayer rel d (acc + mult) (2 * mult))
  | _, _, _, _ => .empty

def dpLoop {n : ℕ} (rel : Fin n → Fin n → Bool) : ℕ → BitTrie → BitTrie → BitTrie
  | 0, layer, acc => acc.merge n layer
  | k + 1, layer, acc =>
    let nextLayer : BitTrie := layer.expandLayer rel n 0 1
    dpLoop rel k nextLayer (acc.merge n layer)

def buildDPMap {n : ℕ} (rel : Fin n → Fin n → Bool) : BitTrie :=
  dpLoop rel n (BitTrie.insertAdd n .empty 0 1) .empty

def isValidFinDAG {n : ℕ} (rel : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun i =>
    !(rel i i) &&
    (List.finRange n).all fun j =>
      (List.finRange n).all fun k =>
        !(rel i j) || !(rel j k) || rel i k

def mkFinDAG {n : ℕ} (rel : Fin n → Fin n → Bool) (hok : isValidFinDAG rel = true) : FinDAG n where
  rel := rel
  irrefl i := by
    have hi := List.all_eq_true.1 hok i (List.mem_finRange i)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
    exact hi.1
  trans i j k hij hjk := by
    have hi := List.all_eq_true.1 hok i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at hi
    have hj := List.all_eq_true.1 hi.2 j (List.mem_finRange j)
    have hk := List.all_eq_true.1 hj k (List.mem_finRange k)
    simp [hij, hjk] at hk
    exact hk

/-- Check a single forced pair `(i, j)` (`i < j < m`) fails strict balance against `total`. -/
def checkPairImbalanced {n : ℕ} (rel : Fin n → Fin n → Bool) (total : ℕ) (i j : Fin n) : Bool :=
  let r' := addEdgeRel rel i j
  let t' := buildDPMap r'
  isValidFinDAG r' &&
  match t'.get? n (2 ^ n - 1) with
  | none => false
  | some c => checkDPMap r' t' c && decide (2 * total < 3 * c ∨ 3 * c < total)

def checkAllPairsImbalanced {n : ℕ} (rel : Fin n → Fin n → Bool) (m total : ℕ) : Bool :=
  checkDPMap rel (buildDPMap rel) total &&
  (List.finRange n).all fun i =>
    if i.val < m then
      (List.finRange n).all fun j =>
        if i.val < j.val ∧ j.val < m then checkPairImbalanced rel total i j else true
    else true

theorem checkAllPairsImbalanced_from_pairs {n : ℕ} (P : FinDAG n) (m total : ℕ)
    (htot_ok : checkDPMap P.rel (buildDPMap P.rel) total = true)
    (hpairs_ok : ∀ i j : Fin n, i.val < j.val → j.val < m →
      checkPairImbalanced P.rel total i j = true) :
    Nat.card (LinExt (FinPoset P)) = total ∧
    ¬ HasStrictBalance (Finset.univ.filter fun x : FinPoset P => x.val.val < m) := by
  have htot : Nat.card (LinExt (FinPoset P)) = total :=
    checkDPMap_sound P (buildDPMap P.rel) total htot_ok
  refine ⟨htot, ?_⟩
  rintro ⟨a, ha, b, hb, hne, h1, h2⟩
  have ha_m : a.val.val < m := (Finset.mem_filter.1 ha).2
  have hb_m : b.val.val < m := (Finset.mem_filter.1 hb).2
  have hcheck : ∀ i j : Fin n, i.val < m → j.val < m → i.val < j.val →
      ¬ ((1 : ℝ) / 3 < prob (fun L : LinExt (FinPoset P) => L.Before ⟨i⟩ ⟨j⟩) ∧
         (1 : ℝ) / 3 < prob (fun L : LinExt (FinPoset P) => L.Before ⟨j⟩ ⟨i⟩)) := by
    intro i j _ hjm hij ⟨hA, hB⟩
    have hj := hpairs_ok i j hij hjm
    dsimp only [checkPairImbalanced] at hj
    rw [Bool.and_eq_true] at hj
    obtain ⟨hvalid, hdp⟩ := hj
    cases hget : (buildDPMap (addEdgeRel P.rel i j)).get? n (2 ^ n - 1) with
    | none => rw [hget] at hdp; cases hdp
    | some c =>
      rw [hget] at hdp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdp
      obtain ⟨hdp_ok, himb⟩ := hdp
      let P' := mkFinDAG (addEdgeRel P.rel i j) hvalid
      have hc_eq : Nat.card {L : LinExt (FinPoset P) // L.Before ⟨i⟩ ⟨j⟩} = c := by
        rw [count_before_eq_addEdge P P' i j rfl]
        exact checkDPMap_sound P' _ c hdp_ok
      have htot_pos : (0 : ℝ) < total := by
        rw [← htot]; exact_mod_cast card_linExt_pos (α := FinPoset P)
      have hprob_eq : prob (fun L : LinExt (FinPoset P) => L.Before ⟨i⟩ ⟨j⟩) =
          (c : ℝ) / (total : ℝ) := by unfold prob; rw [hc_eq, htot]
      have hadd := prob_before_add (α := FinPoset P)
        (show (⟨i⟩ : FinPoset P) ≠ ⟨j⟩ from fun h => hij.ne (congrArg (fun z => z.val.val) h))
      rw [hprob_eq] at hA hadd
      rcases himb with hbig | hsmall
      · have : 2 * (total : ℝ) < 3 * (c : ℝ) := by exact_mod_cast hbig
        have : (2 : ℝ) / 3 < (c : ℝ) / (total : ℝ) := by
          rw [div_lt_div_iff₀ (by norm_num) htot_pos]; linarith
        linarith
      · have : 3 * (c : ℝ) < (total : ℝ) := by exact_mod_cast hsmall
        have : (c : ℝ) / (total : ℝ) < (1 : ℝ) / 3 := by
          rw [div_lt_div_iff₀ htot_pos (by norm_num)]; linarith
        linarith
  have hval_ne : a.val.val ≠ b.val.val := fun h => hne (FinPoset.ext (Fin.ext h))
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hcheck a.val b.val ha_m hb_m hlt ⟨h1, h2⟩
  · exact hcheck b.val a.val hb_m ha_m hgt ⟨h2, h1⟩

theorem checkAllPairsImbalanced_sound {n : ℕ} (P : FinDAG n) (m total : ℕ)
    (hok : checkAllPairsImbalanced P.rel m total = true) :
    Nat.card (LinExt (FinPoset P)) = total ∧
    ¬ HasStrictBalance (Finset.univ.filter fun x : FinPoset P => x.val.val < m) := by
  simp only [checkAllPairsImbalanced, Bool.and_eq_true] at hok
  refine checkAllPairsImbalanced_from_pairs P m total hok.1 fun i j hij hjm => ?_
  have him : i.val < m := lt_trans hij hjm
  have hi := List.all_eq_true.1 hok.2 i (List.mem_finRange i)
  simp only [him, ↓reduceIte] at hi
  have hj := List.all_eq_true.1 hi j (List.mem_finRange j)
  have hcond : i.val < j.val ∧ j.val < m := ⟨hij, hjm⟩
  simpa only [hcond, and_self, ↓reduceIte] using hj

def checkAntiAndCaps {n : ℕ} (rel : Fin n → Fin n → Bool) (m ℓ r : ℕ) : Bool :=
  ((List.finRange n).all fun i =>
    if i.val < m then
      (List.finRange n).all fun j => if j.val < m then !(rel i j) else true
    else true) &&
  ((List.finRange n).all fun x =>
    if m ≤ x.val then
      let isLow := (List.finRange n).any fun t => decide (t.val < m) && rel x t
      let isHigh := (List.finRange n).any fun t => decide (t.val < m) && rel t x
      let omCnt := ((List.finRange n).filter fun t =>
        decide (t.val < m) && !(rel x t) && !(rel t x)).length
      (!isLow || decide (omCnt ≤ ℓ)) && (!isHigh || decide (omCnt ≤ r))
    else true)

theorem checkAntiAndCaps_sound {n : ℕ} (P : FinDAG n) (m ℓ r : ℕ)
    (hok : checkAntiAndCaps P.rel m ℓ r = true) :
    let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < m
    IsDesignatedAntichain T ∧ HasSideCaps T ℓ r := by
  simp only [checkAntiAndCaps, Bool.and_eq_true] at hok
  obtain ⟨hanti_ok, hcaps_ok⟩ := hok
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < m
  have hanti : IsDesignatedAntichain T := by
    intro a ha b hb hne
    have hnot : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ u ≤ v := by
      intro u hu v hv huv hle
      rcases hle with rfl | hlt
      · exact huv rfl
      · have hu' : u.val.val < m := (Finset.mem_filter.1 hu).2
        have hv' : v.val.val < m := (Finset.mem_filter.1 hv).2
        have h1 := List.all_eq_true.1 hanti_ok u.val (List.mem_finRange u.val)
        simp only [hu', ↓reduceIte] at h1
        have h2 := List.all_eq_true.1 h1 v.val (List.mem_finRange v.val)
        simp only [hv', ↓reduceIte, Bool.not_eq_true'] at h2
        have hlt' : P.rel u.val v.val = true := hlt
        rw [h2] at hlt'; cases hlt'
    exact ⟨hnot a ha b hb hne, hnot b hb a ha hne.symm⟩
  have hom_card : ∀ x : FinPoset P, x ∉ T →
      (omissionSet T x).card =
        ((List.finRange n).filter fun t =>
          decide (t.val < m) && !(P.rel x.val t) && !(P.rel t x.val)).length := by
    intro x hx
    have hnd : ((List.finRange n).filter fun t =>
        decide (t.val < m) && !(P.rel x.val t) && !(P.rel t x.val)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      simp only [omissionSet, Finset.mem_filter, T, Finset.mem_univ, true_and] at hy
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true']
      have h1 : P.rel x.val y.val = false := by
        cases hb : P.rel x.val y.val; rfl; exfalso; exact hy.2.1 (Or.inr hb)
      have h2 : P.rel y.val x.val = false := by
        cases hb : P.rel y.val x.val; rfl; exfalso; exact hy.2.2 (Or.inr hb)
      exact ⟨⟨hy.1, h1⟩, h2⟩
    · intro a _ b _ h; exact FinPoset.ext h
    · intro t ht
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true'] at ht
      refine ⟨⟨t⟩, ?_, rfl⟩
      simp only [omissionSet, Finset.mem_filter, T, Finset.mem_univ, true_and]
      have hne : x ≠ ⟨t⟩ := fun h =>
        hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h]; exact ht.1.1⟩)
      refine ⟨ht.1.1, ?_, ?_⟩
      · rintro (rfl | hlt); exact hne rfl
        have hlt' : P.rel x.val t = true := hlt; rw [ht.1.2] at hlt'; cases hlt'
      · rintro (rfl | hlt); exact hne rfl
        have hlt' : P.rel t x.val = true := hlt; rw [ht.2] at hlt'; cases hlt'
  refine ⟨hanti, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxnot, t, htT, hxt⟩ := mem_lowerDist.1 hx
    have hxm : m ≤ x.val.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxnot; exact hxnot
    have h1 := List.all_eq_true.1 hcaps_ok x.val (List.mem_finRange x.val)
    simp only [hxm, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h1
    have hlow : ((List.finRange n).any fun u => decide (u.val < m) && P.rel x.val u) = true :=
      List.any_eq_true.2 ⟨t.val, List.mem_finRange _, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(Finset.mem_filter.1 htT).2, hxt⟩⟩
    rw [hom_card x hxnot]
    rcases h1.1 with hf | hle
    · rw [hlow] at hf; cases hf
    · exact hle
  · intro x hx
    obtain ⟨hxnot, t, htT, htx⟩ := mem_upperDist.1 hx
    have hxm : m ≤ x.val.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxnot; exact hxnot
    have h1 := List.all_eq_true.1 hcaps_ok x.val (List.mem_finRange x.val)
    simp only [hxm, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h1
    have hhigh : ((List.finRange n).any fun u => decide (u.val < m) && P.rel u x.val) = true :=
      List.any_eq_true.2 ⟨t.val, List.mem_finRange _, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(Finset.mem_filter.1 htT).2, htx⟩⟩
    rw [hom_card x hxnot]
    rcases h1.2 with hf | hle
    · rw [hhigh] at hf; cases hf
    · exact hle

def checkDisjointOmissions {n : ℕ} (rel : Fin n → Fin n → Bool) (m : ℕ) : Bool :=
  let om (x t : Fin n) : Bool := decide (t.val < m) && !(rel x t) && !(rel t x)
  let sameOm (x y : Fin n) : Bool := (List.finRange n).all fun t => om x t == om y t
  let disjOm (x y : Fin n) : Bool := (List.finRange n).all fun t => !(om x t && om y t)
  let isLow (x : Fin n) : Bool :=
    decide (m ≤ x.val) && (List.finRange n).any fun t => decide (t.val < m) && rel x t
  let isHigh (x : Fin n) : Bool :=
    decide (m ≤ x.val) && (List.finRange n).any fun t => decide (t.val < m) && rel t x
  ((List.finRange n).all fun x => (List.finRange n).all fun y =>
    if isLow x && isLow y then sameOm x y || disjOm x y else true) &&
  ((List.finRange n).all fun x => (List.finRange n).all fun y =>
    if isHigh x && isHigh y then sameOm x y || disjOm x y else true)

theorem checkDisjointOmissions_sound {n : ℕ} (P : FinDAG n) (m : ℕ)
    (hok : checkDisjointOmissions P.rel m = true) :
    HasDisjointOmissions (Finset.univ.filter fun x : FinPoset P => x.val.val < m) := by
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < m
  let om (x t : Fin n) : Bool := decide (t.val < m) && !(P.rel x t) && !(P.rel t x)
  have hom_iff : ∀ (x : FinPoset P), m ≤ x.val.val → ∀ (t : FinPoset P),
      t ∈ omissionSet T x ↔ om x.val t.val = true := by
    intro x hxm t
    simp only [omissionSet, Finset.mem_filter, T, Finset.mem_univ, true_and, om, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨htm, h1, h2⟩
      refine ⟨⟨htm, ?_⟩, ?_⟩
      · cases hb : P.rel x.val t.val; rfl; exfalso; exact h1 (Or.inr hb)
      · cases hb : P.rel t.val x.val; rfl; exfalso; exact h2 (Or.inr hb)
    · rintro ⟨⟨htm, h1⟩, h2⟩
      have hne : x ≠ t := fun h => by have := congrArg (fun z => z.val.val) h; omega
      refine ⟨htm, ?_, ?_⟩
      · rintro (rfl | hlt); exact hne rfl
        have hlt' : P.rel x.val t.val = true := hlt; rw [h1] at hlt'; cases hlt'
      · rintro (rfl | hlt); exact hne rfl
        have hlt' : P.rel t.val x.val = true := hlt; rw [h2] at hlt'; cases hlt'
  have hstep : ∀ x y : FinPoset P, m ≤ x.val.val → m ≤ y.val.val →
      (((List.finRange n).all fun t => om x.val t == om y.val t) ||
       ((List.finRange n).all fun t => !(om x.val t && om y.val t))) = true →
      omissionSet T x ≠ omissionSet T y → Disjoint (omissionSet T x) (omissionSet T y) := by
    intro x y hxm hym hor hne
    simp only [Bool.or_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at hor
    rcases hor with hsame | hdisj
    · exfalso; apply hne; ext t
      rw [hom_iff x hxm t, hom_iff y hym t, hsame t.val (List.mem_finRange _)]
    · rw [Finset.disjoint_left]; intro t htx hty
      have h1 := (hom_iff x hxm t).1 htx
      have h2 := (hom_iff y hym t).1 hty
      have h3 := hdisj t.val (List.mem_finRange _)
      rw [h1, h2] at h3; cases h3
  simp only [checkDisjointOmissions, Bool.and_eq_true] at hok
  constructor
  · intro x hx y hy hne
    obtain ⟨hxnot, tx, htxT, hxt⟩ := mem_lowerDist.1 hx
    obtain ⟨hynot, ty, htyT, hyt⟩ := mem_lowerDist.1 hy
    have hxm : m ≤ x.val.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxnot; exact hxnot
    have hym : m ≤ y.val.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hynot; exact hynot
    have hxy := List.all_eq_true.1 (List.all_eq_true.1 hok.1 x.val (List.mem_finRange _))
      y.val (List.mem_finRange _)
    have hlowX : ((List.finRange n).any fun t => decide (t.val < m) && P.rel x.val t) = true :=
      List.any_eq_true.2 ⟨tx.val, List.mem_finRange _, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(Finset.mem_filter.1 htxT).2, hxt⟩⟩
    have hlowY : ((List.finRange n).any fun t => decide (t.val < m) && P.rel y.val t) = true :=
      List.any_eq_true.2 ⟨ty.val, List.mem_finRange _, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(Finset.mem_filter.1 htyT).2, hyt⟩⟩
    simp only [hxm, hym, decide_true, hlowX, hlowY, and_self, ↓reduceIte] at hxy
    exact hstep x y hxm hym hxy hne
  · intro x hx y hy hne
    obtain ⟨hxnot, tx, htxT, htx⟩ := mem_upperDist.1 hx
    obtain ⟨hynot, ty, htyT, hty⟩ := mem_upperDist.1 hy
    have hxm : m ≤ x.val.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxnot; exact hxnot
    have hym : m ≤ y.val.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hynot; exact hynot
    have hxy := List.all_eq_true.1 (List.all_eq_true.1 hok.2 x.val (List.mem_finRange _))
      y.val (List.mem_finRange _)
    have hhighX : ((List.finRange n).any fun t => decide (t.val < m) && P.rel t x.val) = true :=
      List.any_eq_true.2 ⟨tx.val, List.mem_finRange _, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(Finset.mem_filter.1 htxT).2, htx⟩⟩
    have hhighY : ((List.finRange n).any fun t => decide (t.val < m) && P.rel t y.val) = true :=
      List.any_eq_true.2 ⟨ty.val, List.mem_finRange _, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(Finset.mem_filter.1 htyT).2, hty⟩⟩
    simp only [hxm, hym, decide_true, hhighX, hhighY, and_self, ↓reduceIte] at hxy
    exact hstep x y hxm hym hxy hne

end VerifiedIdealDP

/-! ## Section 3: Sharp Concrete Counterexample Posets -/

section ConcreteWitnesses

/-- **`n = 7, |T| = 3` (`k = 0` disjoint / cap `(1, 1)` sharp witness)**:
`T = {0, 1, 2}`, lower chain `3 < 4` omitting `{0}`, upper chain `5 < 6` omitting `{2}`, `D < U`. -/
def relN7 (a b : Fin 7) : Bool :=
  let i := a.val; let j := b.val
  (i == 3 && j == 4) ||
  (i == 5 && j == 6) ||
  ((i == 3 || i == 4) && (j == 1 || j == 2 || j == 5 || j == 6)) ||
  ((i == 0 || i == 1) && (j == 5 || j == 6))

private theorem valid_N7 : isValidFinDAG relN7 = true := by decide
private theorem caps_N7 : checkAntiAndCaps relN7 3 1 1 = true := by decide
private theorem disj_N7 : checkDisjointOmissions relN7 3 = true := by decide
private theorem imb_N7 : checkAllPairsImbalanced relN7 3 18 = true := by decide

theorem witness_n7_k0 :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      Fintype.card α = 7 ∧ T.card = 3 ∧
      IsDesignatedAntichain T ∧ HasSideCaps T 1 1 ∧ HasDisjointOmissions T ∧
      Nat.card (LinExt α) = 18 ∧ ¬ HasStrictBalance T := by
  let P := mkFinDAG relN7 valid_N7
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < 3
  obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 3 1 1 caps_N7
  obtain ⟨htot, hno⟩ := checkAllPairsImbalanced_sound P 3 18 imb_N7
  have hTcard : T.card = 3 := by decide
  have hdisj : HasDisjointOmissions T := checkDisjointOmissions_sound P 3 disj_N7
  exact ⟨FinPoset P, inferInstance, inferInstance, T, Fintype.card_fin 7, hTcard,
    hanti, hcaps, hdisj, htot, hno⟩

/-- **`n = 11, |T| = 4` (`k = 1` overlap sharp witness, `balance-overlap-thresholds.md`)**:
`T = {0..3}`, lower chain `4 < 5 < 6 < 7 < 8` (`4,5,6` omit `{0}`, `7,8` omit `{0,1}`),
upper chain `9 < 10` (both omit `{3}`), `D < U`. 154 extensions. -/
def relN11 (a b : Fin 11) : Bool :=
  let i := a.val; let j := b.val
  (4 ≤ i && i < j && j ≤ 8) ||
  (i == 9 && j == 10) ||
  (4 ≤ i && i ≤ 8 && 9 ≤ j) ||
  (4 ≤ i && i ≤ 6 && (j == 1 || j == 2 || j == 3)) ||
  (7 ≤ i && i ≤ 8 && (j == 2 || j == 3)) ||
  (i ≤ 2 && 9 ≤ j)

private theorem valid_N11 : isValidFinDAG relN11 = true := by decide
private theorem caps_N11 : checkAntiAndCaps relN11 4 2 1 = true := by decide
private theorem imb_N11 : checkAllPairsImbalanced relN11 4 154 = true := by decide

theorem witness_n11_k1 :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      Fintype.card α = 11 ∧ T.card = 4 ∧
      IsDesignatedAntichain T ∧ HasSideCaps T 2 1 ∧
      Nat.card (LinExt α) = 154 ∧ ¬ HasStrictBalance T := by
  let P := mkFinDAG relN11 valid_N11
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < 4
  obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 4 2 1 caps_N11
  obtain ⟨htot, hno⟩ := checkAllPairsImbalanced_sound P 4 154 imb_N11
  have hTcard : T.card = 4 := by decide
  exact ⟨FinPoset P, inferInstance, inferInstance, T, Fintype.card_fin 11, hTcard,
    hanti, hcaps, htot, hno⟩

/-- **`n = 15, |T| = 5` (`k = 2` overlap sharp witness, `balance-overlap-thresholds.md`)**:
`T = {0..4}`, lower chain `5..9` (`5,6,7` omit `{0}`, `8,9` omit `{0,1}`),
upper chain `10..14` (`10,11` omit `{3,4}`, `12,13,14` omit `{4}`), `D < U`. 1,374 extensions. -/
def relN15 (a b : Fin 15) : Bool :=
  let i := a.val; let j := b.val
  (5 ≤ i && i < j && j ≤ 9) ||
  (10 ≤ i && i < j && j ≤ 14) ||
  (5 ≤ i && i ≤ 9 && 10 ≤ j) ||
  (5 ≤ i && i ≤ 7 && 1 ≤ j && j ≤ 4) ||
  (8 ≤ i && i ≤ 9 && 2 ≤ j && j ≤ 4) ||
  (i ≤ 2 && 10 ≤ j) ||
  (i == 3 && 12 ≤ j)

private theorem valid_N15 : isValidFinDAG relN15 = true := by decide
private theorem caps_N15 : checkAntiAndCaps relN15 5 2 2 = true := by decide
private theorem imb_N15 : checkAllPairsImbalanced relN15 5 1374 = true := by decide

theorem witness_n15_k2 :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      Fintype.card α = 15 ∧ T.card = 5 ∧
      IsDesignatedAntichain T ∧ HasSideCaps T 2 2 ∧
      Nat.card (LinExt α) = 1374 ∧ ¬ HasStrictBalance T := by
  let P := mkFinDAG relN15 valid_N15
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < 5
  obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 5 2 2 caps_N15
  obtain ⟨htot, hno⟩ := checkAllPairsImbalanced_sound P 5 1374 imb_N15
  have hTcard : T.card = 5 := by decide
  exact ⟨FinPoset P, inferInstance, inferInstance, T, Fintype.card_fin 15, hTcard,
    hanti, hcaps, htot, hno⟩

/-- **`n = 14, |T| = 4` (no-nesting pair-type witness, `balance-overlap-thresholds.md`)**:
lower chains `{4,5}` (omits `{0,2}`) and `{6..11}` (omits `{0,1}`), upper chain `{12,13}`
(omits `{3}`), `D < U`. 6,192 extensions. -/
def relN14 (a b : Fin 14) : Bool :=
  let i := a.val; let j := b.val
  (i == 4 && j == 5) ||
  (6 ≤ i && i < j && j ≤ 11) ||
  (i == 12 && j == 13) ||
  (4 ≤ i && i ≤ 11 && 12 ≤ j) ||
  ((i == 4 || i == 5) && (j == 1 || j == 3)) ||
  (6 ≤ i && i ≤ 11 && (j == 2 || j == 3)) ||
  (i ≤ 2 && 12 ≤ j)

private theorem valid_N14 : isValidFinDAG relN14 = true := by decide
private theorem caps_N14 : checkAntiAndCaps relN14 4 2 1 = true := by decide
private theorem imb_N14 : checkAllPairsImbalanced relN14 4 6192 = true := by decide

theorem witness_n14_pairOnly :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      Fintype.card α = 14 ∧ T.card = 4 ∧
      IsDesignatedAntichain T ∧ HasSideCaps T 2 1 ∧
      Nat.card (LinExt α) = 6192 ∧ ¬ HasStrictBalance T := by
  let P := mkFinDAG relN14 valid_N14
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < 4
  obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 4 2 1 caps_N14
  obtain ⟨htot, hno⟩ := checkAllPairsImbalanced_sound P 4 6192 imb_N14
  have hTcard : T.card = 4 := by decide
  exact ⟨FinPoset P, inferInstance, inferInstance, T, Fintype.card_fin 14, hTcard,
    hanti, hcaps, htot, hno⟩

/-- **`n = 16, |T| = 5` (`balance-five-actual-witness.md`)**:
`T = {0..4}`; `D`: group `{5..8}` (omits `{3}`) below `{9,10}` (omits `{2,3}`);
`U`: `{11,12,13}` (omits `{0,1}`), `{14}` (omits `{0,3}`), both below `{15}` (omits `{0}`); `D < U`.
1,605,888 extensions. -/
def relN16 (a b : Fin 16) : Bool :=
  let i := a.val; let j := b.val
  (5 ≤ i && i ≤ 8 && (j == 9 || j == 10)) ||
  (5 ≤ i && i ≤ 10 && 11 ≤ j) ||
  (11 ≤ i && i ≤ 14 && j == 15) ||
  (5 ≤ i && i ≤ 8 && (j == 0 || j == 1 || j == 2 || j == 4)) ||
  ((i == 9 || i == 10) && (j == 0 || j == 1 || j == 4)) ||
  ((i == 2 || i == 3 || i == 4) && 11 ≤ j && j ≤ 13) ||
  ((i == 1 || i == 2 || i == 4) && j == 14) ||
  (1 ≤ i && i ≤ 4 && j == 15)

private theorem valid_N16 : isValidFinDAG relN16 = true := by decide
private theorem caps_N16 : checkAntiAndCaps relN16 5 2 2 = true := by decide
private theorem tot_N16 : checkDPMap relN16 (buildDPMap relN16) 1605888 = true := by decide
private theorem p16_01 : checkPairImbalanced relN16 1605888 0 1 = true := by decide
private theorem p16_02 : checkPairImbalanced relN16 1605888 0 2 = true := by decide
private theorem p16_03 : checkPairImbalanced relN16 1605888 0 3 = true := by decide
private theorem p16_04 : checkPairImbalanced relN16 1605888 0 4 = true := by decide
private theorem p16_12 : checkPairImbalanced relN16 1605888 1 2 = true := by decide
private theorem p16_13 : checkPairImbalanced relN16 1605888 1 3 = true := by decide
private theorem p16_14 : checkPairImbalanced relN16 1605888 1 4 = true := by decide
private theorem p16_23 : checkPairImbalanced relN16 1605888 2 3 = true := by decide
private theorem p16_24 : checkPairImbalanced relN16 1605888 2 4 = true := by decide
private theorem p16_34 : checkPairImbalanced relN16 1605888 3 4 = true := by decide

private lemma pairs_ok_5 {n : ℕ} (rel : Fin n → Fin n → Bool) (hn : 5 ≤ n) (total : ℕ)
    (h01 : checkPairImbalanced rel total ⟨0, by omega⟩ ⟨1, by omega⟩ = true)
    (h02 : checkPairImbalanced rel total ⟨0, by omega⟩ ⟨2, by omega⟩ = true)
    (h03 : checkPairImbalanced rel total ⟨0, by omega⟩ ⟨3, by omega⟩ = true)
    (h04 : checkPairImbalanced rel total ⟨0, by omega⟩ ⟨4, by omega⟩ = true)
    (h12 : checkPairImbalanced rel total ⟨1, by omega⟩ ⟨2, by omega⟩ = true)
    (h13 : checkPairImbalanced rel total ⟨1, by omega⟩ ⟨3, by omega⟩ = true)
    (h14 : checkPairImbalanced rel total ⟨1, by omega⟩ ⟨4, by omega⟩ = true)
    (h23 : checkPairImbalanced rel total ⟨2, by omega⟩ ⟨3, by omega⟩ = true)
    (h24 : checkPairImbalanced rel total ⟨2, by omega⟩ ⟨4, by omega⟩ = true)
    (h34 : checkPairImbalanced rel total ⟨3, by omega⟩ ⟨4, by omega⟩ = true) :
    ∀ i j : Fin n, i.val < j.val → j.val < 5 → checkPairImbalanced rel total i j = true := by
  intro ⟨iv, hi⟩ ⟨jv, hj⟩ hij hjm
  dsimp only at hij hjm
  have h1 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl
  · have h2 : jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 := by omega
    rcases h2 with rfl | rfl | rfl | rfl <;> assumption
  · have h2 : jv = 2 ∨ jv = 3 ∨ jv = 4 := by omega
    rcases h2 with rfl | rfl | rfl <;> assumption
  · have h2 : jv = 3 ∨ jv = 4 := by omega
    rcases h2 with rfl | rfl <;> assumption
  · have h2 : jv = 4 := by omega
    subst h2; exact h34

theorem witness_n16_five :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      Fintype.card α = 16 ∧ T.card = 5 ∧
      IsDesignatedAntichain T ∧ HasSideCaps T 2 2 ∧
      Nat.card (LinExt α) = 1605888 ∧ ¬ HasStrictBalance T := by
  let P := mkFinDAG relN16 valid_N16
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < 5
  obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 5 2 2 caps_N16
  obtain ⟨htot, hno⟩ := checkAllPairsImbalanced_from_pairs P 5 1605888 tot_N16
    (pairs_ok_5 relN16 (by omega) 1605888
      p16_01 p16_02 p16_03 p16_04 p16_12 p16_13 p16_14 p16_23 p16_24 p16_34)
  have hTcard : T.card = 5 := by decide
  exact ⟨FinPoset P, inferInstance, inferInstance, T, Fintype.card_fin 16, hTcard,
    hanti, hcaps, htot, hno⟩

/-- **`n = 17, |T| = 4` (uniform size-2-only, `k = 1`, `balance-overlap-thresholds.md`)**:
lower chains `{4,5,6}` (omits `{0,2}`) and `{7..14}` (omits `{0,1}`), upper chain `{15,16}`
(omits `{0,3}`), `D < U`. 54,230 extensions. -/
def relN17 (a b : Fin 17) : Bool :=
  let i := a.val; let j := b.val
  (4 ≤ i && i < j && j ≤ 6) ||
  (7 ≤ i && i < j && j ≤ 14) ||
  (i == 15 && j == 16) ||
  (4 ≤ i && i ≤ 14 && 15 ≤ j) ||
  (4 ≤ i && i ≤ 6 && (j == 1 || j == 3)) ||
  (7 ≤ i && i ≤ 14 && (j == 2 || j == 3)) ||
  ((i == 1 || i == 2) && 15 ≤ j)

private theorem valid_N17 : isValidFinDAG relN17 = true := by decide
private theorem caps_N17 : checkAntiAndCaps relN17 4 2 2 = true := by decide
private theorem imb_N17 : checkAllPairsImbalanced relN17 4 54230 = true := by decide

theorem witness_n17_uniform :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      Fintype.card α = 17 ∧ T.card = 4 ∧
      IsDesignatedAntichain T ∧ HasSideCaps T 2 2 ∧
      Nat.card (LinExt α) = 54230 ∧ ¬ HasStrictBalance T := by
  let P := mkFinDAG relN17 valid_N17
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < 4
  obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 4 2 2 caps_N17
  obtain ⟨htot, hno⟩ := checkAllPairsImbalanced_sound P 4 54230 imb_N17
  have hTcard : T.card = 4 := by decide
  exact ⟨FinPoset P, inferInstance, inferInstance, T, Fintype.card_fin 17, hTcard,
    hanti, hcaps, htot, hno⟩

/-- **`n = 21, |T| = 5` (uniform size-2-only, `k = 2`, `balance-overlap-thresholds.md`)**:
lower chains `{5,6}` (omits `{0,2}`) and `{7..12}` (omits `{0,1}`), upper chains `{13,14}`
(omits `{2,4}`) and `{15..20}` (omits `{3,4}`), `D < U`. 2,159,808 extensions. -/
def relN21 (a b : Fin 21) : Bool :=
  let i := a.val; let j := b.val
  (i == 5 && j == 6) ||
  (7 ≤ i && i < j && j ≤ 12) ||
  (i == 13 && j == 14) ||
  (15 ≤ i && i < j && j ≤ 20) ||
  (5 ≤ i && i ≤ 12 && 13 ≤ j) ||
  ((i == 5 || i == 6) && (j == 1 || j == 3 || j == 4)) ||
  (7 ≤ i && i ≤ 12 && (j == 2 || j == 3 || j == 4)) ||
  ((i == 0 || i == 1 || i == 3) && (j == 13 || j == 14)) ||
  ((i == 0 || i == 1 || i == 2) && 15 ≤ j)

private theorem valid_N21 : isValidFinDAG relN21 = true := by decide
private theorem caps_N21 : checkAntiAndCaps relN21 5 2 2 = true := by decide
private theorem tot_N21 : checkDPMap relN21 (buildDPMap relN21) 2159808 = true := by decide
private theorem p21_01 : checkPairImbalanced relN21 2159808 0 1 = true := by decide
private theorem p21_02 : checkPairImbalanced relN21 2159808 0 2 = true := by decide
private theorem p21_03 : checkPairImbalanced relN21 2159808 0 3 = true := by decide
private theorem p21_04 : checkPairImbalanced relN21 2159808 0 4 = true := by decide
private theorem p21_12 : checkPairImbalanced relN21 2159808 1 2 = true := by decide
private theorem p21_13 : checkPairImbalanced relN21 2159808 1 3 = true := by decide
private theorem p21_14 : checkPairImbalanced relN21 2159808 1 4 = true := by decide
private theorem p21_23 : checkPairImbalanced relN21 2159808 2 3 = true := by decide
private theorem p21_24 : checkPairImbalanced relN21 2159808 2 4 = true := by decide
private theorem p21_34 : checkPairImbalanced relN21 2159808 3 4 = true := by decide

theorem witness_n21_uniform :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (T : Finset α),
      Fintype.card α = 21 ∧ T.card = 5 ∧
      IsDesignatedAntichain T ∧ HasSideCaps T 2 2 ∧
      Nat.card (LinExt α) = 2159808 ∧ ¬ HasStrictBalance T := by
  let P := mkFinDAG relN21 valid_N21
  let T : Finset (FinPoset P) := Finset.univ.filter fun x => x.val.val < 5
  obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 5 2 2 caps_N21
  obtain ⟨htot, hno⟩ := checkAllPairsImbalanced_from_pairs P 5 2159808 tot_N21
    (pairs_ok_5 relN21 (by omega) 2159808
      p21_01 p21_02 p21_03 p21_04 p21_12 p21_13 p21_14 p21_23 p21_24 p21_34)
  have hTcard : T.card = 5 := by decide
  exact ⟨FinPoset P, inferInstance, inferInstance, T, Fintype.card_fin 21, hTcard,
    hanti, hcaps, htot, hno⟩

end ConcreteWitnesses

end DesignatedAntichainBalance
