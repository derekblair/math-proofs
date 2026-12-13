import MathProofs.URMTreewidth.Realize

/-!
# Deterministic `2^{O(t log(t+1))} · |T|` Treewidth DP Optimizer for URM

Formalizes the complete end-to-end deterministic dynamic-programming algorithm for maximum
weighted and unweighted uniquely restricted matching on arbitrary finite simple graphs given
a width-`t` nice tree decomposition:
1. `MonoEmb L₁ L₂`: strictly monotone level embeddings with `Fintype` and `≤ 2 ^ L₂` bound.
2. `dpTable w td` and `urmOptimizer w td`: completely computable bottom-up dynamic program
   over canonical bag states `BagState td.bag`.
3. `dpWork td` and `dpWork_le`: explicit transition-evaluation counter proved to satisfy
   `dpWork td ≤ td.nodeCount * 2 ^ ((t + 2) * (18 * Nat.log 2 (t + 2) + 72))` for every
   width-`t` valid nice tree decomposition `td`.
4. `dpTable_sound` and `urmOptimizer_le_maxWeightURM`: soundness via `Realize.lean` and
   `isUniquelyRestricted_of_rankCert`.
5. `dpTable_complete` and `maxWeightURM_le_urmOptimizer`: completeness via
   `exists_rankCert_of_isUniquelyRestricted` and canonical projection `projState`.
6. Headline theorems `urmOptimizer_eq_maxWeightURM` and `urmOptimizer_eq_maxCardURM`.
-/

namespace URMTreewidth

open Finset

section MonoEmb

/-- Strictly monotone level embedding `Fin L₁ → Fin L₂`. -/
abbrev MonoEmb (L₁ L₂ : ℕ) := { ι : Fin L₁ → Fin L₂ // StrictMono ι }

instance instDecidableEqMonoEmb (L₁ L₂ : ℕ) : DecidableEq (MonoEmb L₁ L₂) :=
  fun a b =>
    decidable_of_iff (∀ i, a.1 i = b.1 i)
      ⟨fun h => Subtype.ext (funext h), fun h i => congrFun (congrArg Subtype.val h) i⟩

/-- Two strictly monotone maps `Fin m → Fin n` with equal ranges are equal. -/
lemma strictMono_eq_of_range' {m n : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (hr : ∀ k : Fin n, (∃ i, f i = k) ↔ (∃ i, g i = k)) : f = g := by
  suffices h : ∀ (r : ℕ) (i : Fin m), i.val = r → f i = g i by
    funext i; exact h i.val i rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro i hi
    have hlt_iff : ∀ j : Fin m, f j < f i ↔ g j < f i := by
      intro j
      rcases lt_trichotomy j i with h | h | h
      · rw [ih j.val (hi ▸ h) j rfl]
      · subst h
        refine ⟨fun hc => False.elim ((lt_irrefl _) hc), fun hc => ?_⟩
        obtain ⟨j', hj'⟩ := (hr (g j)).2 ⟨j, rfl⟩
        have hj'_lt : j' < j := hf.lt_iff_lt.1 (hj'.symm ▸ hc)
        have heq : j' = j := hg.injective ((ih j'.val (hi ▸ hj'_lt) j' rfl).symm.trans hj')
        exact False.elim ((ne_of_lt hj'_lt) heq)
      · refine ⟨fun hc => False.elim (not_lt_of_gt (hf h) hc), fun hc => ?_⟩
        obtain ⟨j', hj'⟩ := (hr (g j)).2 ⟨j, rfl⟩
        have hj'_lt : j' < i := hf.lt_iff_lt.1 (hj'.symm ▸ hc)
        have heq : j' = j := hg.injective ((ih j'.val (hi ▸ hj'_lt) j' rfl).symm.trans hj')
        exact False.elim (not_lt_of_gt h (heq ▸ hj'_lt))
    obtain ⟨j, hj⟩ := (hr (f i)).1 ⟨i, rfl⟩
    rcases lt_trichotomy j i with h | rfl | h
    · exact False.elim ((ne_of_lt (hf h)) ((ih j.val (hi ▸ h) j rfl).trans hj))
    · exact hj.symm
    · exact False.elim ((lt_irrefl _) ((hlt_iff i).2 (hj ▸ hg h)))

/-- `MonoEmb L₁ L₂` has at most `2 ^ L₂` elements (encoded injectively by range bitmask). -/
theorem card_monoEmb_le (L₁ L₂ : ℕ) :
    Fintype.card (MonoEmb L₁ L₂) ≤ 2 ^ L₂ := by
  classical
  let enc : MonoEmb L₁ L₂ → (Fin L₂ → Bool) := fun f k => decide (∃ i, f.1 i = k)
  have hinj : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    refine strictMono_eq_of_range' a.2 b.2 fun k => ?_
    exact decide_eq_decide.1 (congrFun hab k)
  calc Fintype.card (MonoEmb L₁ L₂)
      ≤ Fintype.card (Fin L₂ → Bool) := Fintype.card_le_of_injective enc hinj
    _ = 2 ^ L₂ := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end MonoEmb

section DPHelpers

/-- Pointwise addition on `WithBot ℕ` (`⊥` absorbs). -/
def addWB : WithBot ℕ → WithBot ℕ → WithBot ℕ
  | (a : ℕ), (b : ℕ) => ↑(a + b)
  | _, _ => ⊥

/-- Add a nonnegative edge weight `d` to a `WithBot ℕ` DP entry (`⊥` stays `⊥`). -/
def addWeight (d : ℕ) : WithBot ℕ → WithBot ℕ
  | (a : ℕ) => ↑(a + d)
  | ⊥ => ⊥

theorem addWeight_mono {d : ℕ} {x y : WithBot ℕ} (h : x ≤ y) :
    addWeight d x ≤ addWeight d y := by
  cases x with
  | bot => exact bot_le
  | coe a =>
    cases y with
    | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe a) h)
    | coe b =>
      exact WithBot.coe_le_coe.2 (Nat.add_le_add_right (WithBot.coe_le_coe.1 h) d)

theorem addWB_mono {x₁ x₂ y₁ y₂ : WithBot ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    addWB x₁ y₁ ≤ addWB x₂ y₂ := by
  cases x₁ with
  | bot => exact bot_le
  | coe a₁ =>
    cases y₁ with
    | bot => exact bot_le
    | coe b₁ =>
      cases x₂ with
      | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe a₁) hx)
      | coe a₂ =>
        cases y₂ with
        | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe b₁) hy)
        | coe b₂ =>
          exact WithBot.coe_le_coe.2
            (Nat.add_le_add (WithBot.coe_le_coe.1 hx) (WithBot.coe_le_coe.1 hy))

/-- Whenever a finite supremum in `WithBot ℕ` equals a finite value `↑k`, some element of the
index set achieves `↑k`. -/
theorem exists_eq_finset_sup_coe {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → WithBot ℕ) {k : ℕ} (h : s.sup f = ↑k) :
    ∃ i ∈ s, f i = ↑k := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s ha ih =>
    rw [sup_insert] at h
    rcases max_choice (f a) (s.sup f) with hmax | hmax
    · rw [hmax] at h
      exact ⟨a, mem_insert_self a s, h⟩
    · rw [hmax] at h
      obtain ⟨i, hi, hfi⟩ := ih h
      exact ⟨i, mem_insert_of_mem hi, hfi⟩

end DPHelpers

section OptimizerDef

variable {V : Type*} [LinearOrder V]

/-- Computable bottom-up dynamic-programming table over canonical bag states `BagState td.bag`,
returning the maximum achievable weight (`WithBot ℕ`, with `⊥` for infeasible states). -/
def dpTable (w : Sym2 V → ℕ) : (td : NiceTD V) → BagState td.bag → WithBot ℕ
  | .leaf => fun _ => (0 : ℕ)
  | .introV v c => fun (s_p : BagState (insert v c.bag)) =>
      Finset.univ.sup fun s_c : BagState c.bag =>
        Finset.univ.sup fun ι : MonoEmb s_c.numLevels s_p.numLevels =>
          if IntroVStep v s_p s_c ι.1 then dpTable w c s_c else ⊥
  | .forgetV v c => fun (s_p : BagState (c.bag.erase v)) =>
      if hv : v ∈ c.bag then
        Finset.univ.sup fun s_c : BagState c.bag =>
          Finset.univ.sup fun ι : MonoEmb s_p.numLevels s_c.numLevels =>
            if ForgetVStep v hv s_p s_c ι.1 then dpTable w c s_c else ⊥
      else ⊥
  | .introE u v c => fun (s_p : BagState c.bag) =>
      if hu : u ∈ c.bag then
        if hv : v ∈ c.bag then
          Finset.univ.sup fun s_c : BagState c.bag =>
            Finset.univ.sup fun jo : JointOrder2 s_p.numLevels s_c.numLevels =>
              max
                (if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ false s_p s_c jo then dpTable w c s_c else ⊥)
                (if IntroEStep ⟨u, hu⟩ ⟨v, hv⟩ true s_p s_c jo then
                  addWeight (w s(u, v)) (dpTable w c s_c) else ⊥)
        else ⊥
      else ⊥
  | .join a b => fun (s_p : BagState a.bag) =>
      if hbag : a.bag = b.bag then
        Finset.univ.sup fun s_a : BagState a.bag =>
          Finset.univ.sup fun s_b : BagState b.bag =>
            Finset.univ.sup fun jo :
                JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels =>
              if JoinStep s_p s_a (s_b.cast hbag.symm) jo then
                addWB (dpTable w a s_a) (dpTable w b s_b)
              else ⊥
      else ⊥

/-- Computable deterministic treewidth DP optimizer returning the maximum weight of a uniquely
restricted matching of `G` given a valid nice tree decomposition `td`. -/
def urmOptimizer (w : Sym2 V → ℕ) (td : NiceTD V) : ℕ :=
  if h : td.bag = ∅ then
    match dpTable w td (BagState.empty.cast h.symm) with
    | ⊥ => 0
    | (k : ℕ) => k
  else 0

/-- Exact deterministic transition-evaluation count mirroring the loops of `dpTable`. -/
def dpWork : NiceTD V → ℕ
  | .leaf => 1
  | .introV v c =>
      dpWork c +
        ∑ s_p : BagState (insert v c.bag),
          ∑ s_c : BagState c.bag, Fintype.card (MonoEmb s_c.numLevels s_p.numLevels)
  | .forgetV v c =>
      dpWork c +
        ∑ s_p : BagState (c.bag.erase v),
          ∑ s_c : BagState c.bag, Fintype.card (MonoEmb s_p.numLevels s_c.numLevels)
  | .introE _ _ c =>
      dpWork c +
        ∑ s_p : BagState c.bag,
          ∑ s_c : BagState c.bag, 2 * Fintype.card (JointOrder2 s_p.numLevels s_c.numLevels)
  | .join a b =>
      dpWork a + dpWork b +
        if hbag : a.bag = b.bag then
          ∑ s_p : BagState a.bag,
            ∑ s_a : BagState a.bag,
              ∑ s_b : BagState b.bag,
                Fintype.card
                  (JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels)
        else 0

/-- Per-bag exponential factor
`2 ^ ((t + 2) * (18 * Nat.log 2 (t + 2) + 72)) = 2^{O(t log(t + 1))}`. -/
def dpStepBound (t : ℕ) : ℕ :=
  2 ^ ((t + 2) * (18 * Nat.log 2 (t + 2) + 72))

private lemma card_bagState_le_of_card_le {B : Finset V} {t : ℕ} (hB : B.card ≤ t + 1) :
    Fintype.card (BagState B) ≤ 2 ^ ((t + 2) * (6 * Nat.log 2 (t + 2) + 15)) := by
  refine (card_bagState_le B).trans ?_
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h1 : B.card + 1 ≤ t + 2 := by omega
  have h2 : Nat.log 2 (B.card + 1) ≤ Nat.log 2 (t + 2) := Nat.log_mono_right h1
  exact Nat.mul_le_mul h1 (by omega)

omit [LinearOrder V] in
private lemma numLevels_le_three_mul {B : Finset V} (s : BagState B) :
    s.numLevels ≤ 3 * B.card :=
  Nat.lt_succ_iff.1 s.1.1.isLt

/-- **Deterministic `2^{O(t log(t+1))} · |T|` Transition-Work Bound**: for every valid width-`t`
nice tree decomposition `td`, the total number of transition evaluations performed by `dpTable`
is at most `td.nodeCount * 2 ^ ((t + 2) * (18 * Nat.log 2 (t + 2) + 72))`. -/
theorem dpWork_le {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}
    (hsub : NiceTD.SubtreeValid G t td) :
    dpWork td ≤ td.nodeCount * dpStepBound t := by
  let S := 2 ^ ((t + 2) * (6 * Nat.log 2 (t + 2) + 15))
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ (by decide)
  have hS3_le : S * (S * (S * 8 ^ (9 * (t + 1)))) ≤ dpStepBound t := by
    have h8 : 8 ^ (9 * (t + 1)) = 2 ^ (27 * (t + 1)) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
      congr 1; omega
    have h27 : 27 * (t + 1) ≤ 27 * (t + 2) := by omega
    calc S * (S * (S * 8 ^ (9 * (t + 1))))
        = 2 ^ ((t + 2) * (6 * Nat.log 2 (t + 2) + 15)) *
          (2 ^ ((t + 2) * (6 * Nat.log 2 (t + 2) + 15)) *
          (2 ^ ((t + 2) * (6 * Nat.log 2 (t + 2) + 15)) * 2 ^ (27 * (t + 1)))) := by
          simp only [S, h8]
      _ = 2 ^ ((t + 2) * (6 * Nat.log 2 (t + 2) + 15) +
            ((t + 2) * (6 * Nat.log 2 (t + 2) + 15) +
            ((t + 2) * (6 * Nat.log 2 (t + 2) + 15) + 27 * (t + 1)))) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ ((t + 2) * (18 * Nat.log 2 (t + 2) + 72)) := by
          apply Nat.pow_le_pow_right (by decide : 0 < 2)
          have : 3 * ((t + 2) * (6 * Nat.log 2 (t + 2) + 15)) + 27 * (t + 1) ≤
              (t + 2) * (18 * Nat.log 2 (t + 2) + 72) := by
            have := Nat.mul_le_mul_left 27 (show t + 1 ≤ t + 2 by omega)
            linarith
          omega
  induction td with
  | leaf =>
    simp only [dpWork, NiceTD.nodeCount, one_mul, dpStepBound]
    exact Nat.one_le_pow _ _ (by decide)
  | introV v c ih =>
    have hc_work := ih hsub.2.2
    have hBp : (insert v c.bag).card ≤ t + 1 := hsub.2.1
    have hBc : c.bag.card ≤ t + 1 := NiceTD.bag_card_le hsub.2.2
    have hSp : Fintype.card (BagState (insert v c.bag)) ≤ S := card_bagState_le_of_card_le hBp
    have hSc : Fintype.card (BagState c.bag) ≤ S := card_bagState_le_of_card_le hBc
    have hnode : (∑ s_p : BagState (insert v c.bag),
        ∑ s_c : BagState c.bag, Fintype.card (MonoEmb s_c.numLevels s_p.numLevels)) ≤
        dpStepBound t := by
      have hterm : ∀ (s_p : BagState (insert v c.bag)) (s_c : BagState c.bag),
          Fintype.card (MonoEmb s_c.numLevels s_p.numLevels) ≤ 8 ^ (9 * (t + 1)) := by
        intro s_p s_c
        have hLp : s_p.numLevels ≤ 3 * (t + 1) := by
          have := numLevels_le_three_mul s_p; omega
        calc Fintype.card (MonoEmb s_c.numLevels s_p.numLevels)
            ≤ 2 ^ s_p.numLevels := card_monoEmb_le _ _
          _ ≤ 2 ^ (3 * (t + 1)) := Nat.pow_le_pow_right (by decide) hLp
          _ ≤ (2 ^ 3) ^ (9 * (t + 1)) := by
              rw [← pow_mul]
              apply Nat.pow_le_pow_right (by decide); omega
      calc (∑ s_p : BagState (insert v c.bag),
              ∑ s_c : BagState c.bag, Fintype.card (MonoEmb s_c.numLevels s_p.numLevels))
          ≤ ∑ _s_p : BagState (insert v c.bag),
              ∑ _s_c : BagState c.bag, 8 ^ (9 * (t + 1)) :=
            Finset.sum_le_sum fun s_p _ => Finset.sum_le_sum fun s_c _ => hterm s_p s_c
        _ = Fintype.card (BagState (insert v c.bag)) *
              (Fintype.card (BagState c.bag) * 8 ^ (9 * (t + 1))) := by
            simp
        _ ≤ S * (S * 8 ^ (9 * (t + 1))) := by gcongr
        _ ≤ S * (S * (S * 8 ^ (9 * (t + 1)))) := by
            have : S * 8 ^ (9 * (t + 1)) ≤ S * (S * 8 ^ (9 * (t + 1))) :=
              Nat.le_mul_of_pos_left _ (by omega)
            exact Nat.mul_le_mul_left S this
        _ ≤ dpStepBound t := hS3_le
    simp only [dpWork, NiceTD.nodeCount, Nat.add_mul, one_mul]
    exact Nat.add_le_add hc_work hnode
  | forgetV v c ih =>
    have hc_work := ih hsub.2
    have hBc : c.bag.card ≤ t + 1 := NiceTD.bag_card_le hsub.2
    have hBp : (c.bag.erase v).card ≤ t + 1 := card_erase_le.trans hBc
    have hSp : Fintype.card (BagState (c.bag.erase v)) ≤ S := card_bagState_le_of_card_le hBp
    have hSc : Fintype.card (BagState c.bag) ≤ S := card_bagState_le_of_card_le hBc
    have hnode : (∑ s_p : BagState (c.bag.erase v),
        ∑ s_c : BagState c.bag, Fintype.card (MonoEmb s_p.numLevels s_c.numLevels)) ≤
        dpStepBound t := by
      have hterm : ∀ (s_p : BagState (c.bag.erase v)) (s_c : BagState c.bag),
          Fintype.card (MonoEmb s_p.numLevels s_c.numLevels) ≤ 8 ^ (9 * (t + 1)) := by
        intro s_p s_c
        have hLc : s_c.numLevels ≤ 3 * (t + 1) := by have := numLevels_le_three_mul s_c; omega
        calc Fintype.card (MonoEmb s_p.numLevels s_c.numLevels)
            ≤ 2 ^ s_c.numLevels := card_monoEmb_le _ _
          _ ≤ 2 ^ (3 * (t + 1)) := Nat.pow_le_pow_right (by decide) hLc
          _ ≤ (2 ^ 3) ^ (9 * (t + 1)) := by
              rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); omega
      calc (∑ s_p : BagState (c.bag.erase v),
              ∑ s_c : BagState c.bag, Fintype.card (MonoEmb s_p.numLevels s_c.numLevels))
          ≤ ∑ _s_p : BagState (c.bag.erase v),
              ∑ _s_c : BagState c.bag, 8 ^ (9 * (t + 1)) :=
            Finset.sum_le_sum fun s_p _ => Finset.sum_le_sum fun s_c _ => hterm s_p s_c
        _ = Fintype.card (BagState (c.bag.erase v)) *
              (Fintype.card (BagState c.bag) * 8 ^ (9 * (t + 1))) := by simp
        _ ≤ S * (S * 8 ^ (9 * (t + 1))) := by gcongr
        _ ≤ S * (S * (S * 8 ^ (9 * (t + 1)))) :=
            Nat.mul_le_mul_left S (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ dpStepBound t := hS3_le
    simp only [dpWork, NiceTD.nodeCount, Nat.add_mul, one_mul]
    exact Nat.add_le_add hc_work hnode
  | introE u v c ih =>
    have hc_work := ih hsub.2.2.2.2
    have hBc : c.bag.card ≤ t + 1 := NiceTD.bag_card_le hsub.2.2.2.2
    have hSc : Fintype.card (BagState c.bag) ≤ S := card_bagState_le_of_card_le hBc
    have hnode : (∑ s_p : BagState c.bag,
        ∑ s_c : BagState c.bag, 2 * Fintype.card (JointOrder2 s_p.numLevels s_c.numLevels)) ≤
        dpStepBound t := by
      have hterm : ∀ (s_p s_c : BagState c.bag),
          2 * Fintype.card (JointOrder2 s_p.numLevels s_c.numLevels) ≤ 8 ^ (9 * (t + 1)) := by
        intro s_p s_c
        have hLp : s_p.numLevels ≤ 3 * (t + 1) := by have := numLevels_le_three_mul s_p; omega
        have hLc : s_c.numLevels ≤ 3 * (t + 1) := by have := numLevels_le_three_mul s_c; omega
        calc 2 * Fintype.card (JointOrder2 s_p.numLevels s_c.numLevels)
            ≤ 2 * 4 ^ (s_p.numLevels + s_c.numLevels) :=
              Nat.mul_le_mul_left 2 (card_jointOrder2_le _ _)
          _ ≤ 2 * 4 ^ (6 * (t + 1)) :=
              Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
          _ = 2 ^ (1 + 2 * (6 * (t + 1))) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_add, pow_one]
          _ ≤ (2 ^ 3) ^ (9 * (t + 1)) := by
              rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); omega
      calc (∑ s_p : BagState c.bag,
              ∑ s_c : BagState c.bag, 2 * Fintype.card (JointOrder2 s_p.numLevels s_c.numLevels))
          ≤ ∑ _s_p : BagState c.bag,
              ∑ _s_c : BagState c.bag, 8 ^ (9 * (t + 1)) :=
            Finset.sum_le_sum fun s_p _ => Finset.sum_le_sum fun s_c _ => hterm s_p s_c
        _ = Fintype.card (BagState c.bag) *
              (Fintype.card (BagState c.bag) * 8 ^ (9 * (t + 1))) := by simp
        _ ≤ S * (S * 8 ^ (9 * (t + 1))) := by gcongr
        _ ≤ S * (S * (S * 8 ^ (9 * (t + 1)))) :=
            Nat.mul_le_mul_left S (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ dpStepBound t := hS3_le
    simp only [dpWork, NiceTD.nodeCount, Nat.add_mul, one_mul]
    exact Nat.add_le_add hc_work hnode
  | join a b iha ihb =>
    have ha_work := iha hsub.2.2.2.1
    have hb_work := ihb hsub.2.2.2.2
    have hBa : a.bag.card ≤ t + 1 := NiceTD.bag_card_le hsub.2.2.2.1
    have hBb : b.bag.card ≤ t + 1 := NiceTD.bag_card_le hsub.2.2.2.2
    have hSa : Fintype.card (BagState a.bag) ≤ S := card_bagState_le_of_card_le hBa
    have hSb : Fintype.card (BagState b.bag) ≤ S := card_bagState_le_of_card_le hBb
    have hbag : a.bag = b.bag := hsub.1
    have hnode : (∑ s_p : BagState a.bag, ∑ s_a : BagState a.bag, ∑ s_b : BagState b.bag,
        Fintype.card (JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels)) ≤
        dpStepBound t := by
      have hterm : ∀ (s_p s_a : BagState a.bag) (s_b : BagState b.bag),
          Fintype.card (JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels) ≤
            8 ^ (9 * (t + 1)) := by
        intro s_p s_a s_b
        have hLp : s_p.numLevels ≤ 3 * (t + 1) := by have := numLevels_le_three_mul s_p; omega
        have hLa : s_a.numLevels ≤ 3 * (t + 1) := by have := numLevels_le_three_mul s_a; omega
        have hLb : (s_b.cast hbag.symm).numLevels ≤ 3 * (t + 1) := by
          rw [BagState.cast_numLevels]; have := numLevels_le_three_mul s_b; omega
        exact (card_jointOrder3_le _ _ _).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      calc (∑ s_p : BagState a.bag, ∑ s_a : BagState a.bag, ∑ s_b : BagState b.bag,
              Fintype.card (JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hbag.symm).numLevels))
          ≤ ∑ _s_p : BagState a.bag, ∑ _s_a : BagState a.bag, ∑ _s_b : BagState b.bag,
              8 ^ (9 * (t + 1)) :=
            Finset.sum_le_sum fun s_p _ => Finset.sum_le_sum fun s_a _ =>
              Finset.sum_le_sum fun s_b _ => hterm s_p s_a s_b
        _ = Fintype.card (BagState a.bag) *
              (Fintype.card (BagState a.bag) *
                (Fintype.card (BagState b.bag) * 8 ^ (9 * (t + 1)))) := by simp
        _ ≤ S * (S * (S * 8 ^ (9 * (t + 1)))) := by gcongr
        _ ≤ dpStepBound t := hS3_le
    simp only [dpWork, hbag, ↓reduceDIte, NiceTD.nodeCount, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add ha_work hb_work) hnode

end OptimizerDef

section Soundness

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Inductive soundness of `dpTable`: every finite DP value `↑k` at state `s` is realized by a
genuine partial matching, saturated set, rational rank function, and level embedding. -/
theorem dpTable_sound {G : SimpleGraph V} {t : ℕ} (w : Sym2 V → ℕ)
    {td : NiceTD V} (hsub : NiceTD.SubtreeValid G t td) :
    ∀ (s : BagState td.bag) (k : ℕ), dpTable w td s = ↑k → Realizes G w td s k := by
  induction td with
  | leaf =>
    intro s k hk
    simp only [dpTable] at hk
    have hk0 : k = 0 := (WithBot.coe_injective hk).symm
    subst hk0
    exact realizes_leaf G w s
  | introV v c ih =>
    intro s_p k hk
    simp only [dpTable] at hk
    obtain ⟨s_c, _, h1⟩ := exists_eq_finset_sup_coe Finset.univ _ hk
    obtain ⟨ι, _, h2⟩ := exists_eq_finset_sup_coe Finset.univ _ h1
    by_cases hstep : IntroVStep v s_p s_c ι.1
    · simp only [hstep, ↓reduceIte] at h2
      exact realizes_introV hsub hstep (ih hsub.2.2 s_c k h2)
    · simp only [hstep, ↓reduceIte] at h2; cases h2
  | forgetV v c ih =>
    intro s_p k hk
    simp only [dpTable, hsub.1, ↓reduceDIte] at hk
    obtain ⟨s_c, _, h1⟩ := exists_eq_finset_sup_coe Finset.univ _ hk
    obtain ⟨ι, _, h2⟩ := exists_eq_finset_sup_coe Finset.univ _ h1
    by_cases hstep : ForgetVStep v hsub.1 s_p s_c ι.1
    · simp only [hstep, ↓reduceIte] at h2
      exact realizes_forgetV hsub hstep (ih hsub.2 s_c k h2)
    · simp only [hstep, ↓reduceIte] at h2; cases h2
  | introE u v c ih =>
    intro (s_p : BagState c.bag) k hk
    simp only [dpTable, hsub.2.1, hsub.2.2.1, ↓reduceDIte] at hk
    obtain ⟨s_c, _, h1⟩ := exists_eq_finset_sup_coe Finset.univ _ hk
    obtain ⟨jo, _, h2⟩ := exists_eq_finset_sup_coe Finset.univ _ h1
    rcases max_choice
        (if IntroEStep ⟨u, hsub.2.1⟩ ⟨v, hsub.2.2.1⟩ false s_p s_c jo then dpTable w c s_c else ⊥)
        (if IntroEStep ⟨u, hsub.2.1⟩ ⟨v, hsub.2.2.1⟩ true s_p s_c jo then
          addWeight (w s(u, v)) (dpTable w c s_c) else ⊥) with hmax | hmax
    · rw [hmax] at h2
      by_cases hstep : IntroEStep ⟨u, hsub.2.1⟩ ⟨v, hsub.2.2.1⟩ false s_p s_c jo
      · simp only [hstep, ↓reduceIte] at h2
        simpa using realizes_introE hsub hstep (ih hsub.2.2.2.2 s_c k h2)
      · simp only [hstep, ↓reduceIte] at h2; cases h2
    · rw [hmax] at h2
      by_cases hstep : IntroEStep ⟨u, hsub.2.1⟩ ⟨v, hsub.2.2.1⟩ true s_p s_c jo
      · simp only [hstep, ↓reduceIte] at h2
        cases hc : dpTable w c s_c with
        | bot => rw [hc] at h2; simp [addWeight] at h2
        | coe k_c =>
          rw [hc] at h2
          have hkeq : k_c + w s(u, v) = k := WithBot.coe_injective h2
          rw [← hkeq]
          simpa using realizes_introE hsub hstep (ih hsub.2.2.2.2 s_c k_c hc)
      · simp only [hstep, ↓reduceIte] at h2; cases h2
  | join a b iha ihb =>
    intro (s_p : BagState a.bag) k hk
    simp only [dpTable, hsub.1, ↓reduceDIte] at hk
    obtain ⟨s_a, _, h1⟩ := exists_eq_finset_sup_coe Finset.univ _ hk
    obtain ⟨s_b, _, h2⟩ := exists_eq_finset_sup_coe Finset.univ _ h1
    obtain ⟨jo, _, h3⟩ := exists_eq_finset_sup_coe Finset.univ _ h2
    by_cases hstep : JoinStep s_p s_a (s_b.cast hsub.1.symm) jo
    · simp only [hstep, ↓reduceIte] at h3
      cases ha : dpTable w a s_a with
      | bot => rw [ha] at h3; simp [addWB] at h3
      | coe k_a =>
        cases hb : dpTable w b s_b with
        | bot => rw [ha, hb] at h3; simp [addWB] at h3
        | coe k_b =>
          rw [ha, hb] at h3
          have hkeq : k_a + k_b = k := WithBot.coe_injective h3
          rw [← hkeq]
          exact realizes_join hsub hstep (iha hsub.2.2.2.1 s_a k_a ha)
            (ihb hsub.2.2.2.2 s_b k_b hb)
    · simp only [hstep, ↓reduceIte] at h3; cases h3

/-- **Optimizer Soundness**: for any valid nice tree decomposition `td` of `G`, the DP value
`urmOptimizer w td` never exceeds `maxWeightURM G w`. -/
theorem urmOptimizer_le_maxWeightURM {G : SimpleGraph V} {t : ℕ} (w : Sym2 V → ℕ)
    {td : NiceTD V} (hroot : NiceTD.RootValid G t td) :
    urmOptimizer w td ≤ maxWeightURM G w := by
  unfold urmOptimizer
  simp only [hroot.2.1, ↓reduceDIte]
  cases h : dpTable w td (BagState.empty.cast hroot.2.1.symm) with
  | bot => exact Nat.zero_le _
  | coe k =>
    obtain ⟨M, hurm, hMw⟩ :=
      realizes_root_isUniquelyRestricted hroot (dpTable_sound w hroot.1 _ k h)
    rw [← hMw]
    exact matchWeight_le_maxWeightURM (w := w) hurm

end Soundness

section Completeness

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Strictly monotone level inclusion from `A : Finset ℚ` into `B : Finset ℚ` when `A ⊆ B`. -/
noncomputable def embSub {A B : Finset ℚ} (h : A ⊆ B) : Fin A.card → Fin B.card :=
  fun i => (B.orderIsoOfFin rfl).symm ⟨(A.orderIsoOfFin rfl i).1, h (A.orderIsoOfFin rfl i).2⟩

lemma embSub_strictMono {A B : Finset ℚ} (h : A ⊆ B) : StrictMono (embSub h) := by
  intro i j hij
  exact (B.orderIsoOfFin rfl).symm.strictMono ((A.orderIsoOfFin rfl).strictMono hij)

lemma orderIso_embSub {A B : Finset ℚ} (h : A ⊆ B) (i : Fin A.card) :
    (B.orderIsoOfFin rfl (embSub h i)).1 = (A.orderIsoOfFin rfl i).1 := by
  simp [embSub]

/-- Canonical `JointOrder2` interleaving two finite sets `A, B : Finset ℚ` into `A ∪ B`. -/
noncomputable def jointOrder2OfFinsets (A B : Finset ℚ) : JointOrder2 A.card B.card where
  L := ⟨(A ∪ B).card, Nat.lt_succ_of_le (card_union_le A B)⟩
  ι₁ := embSub subset_union_left
  ι₂ := embSub subset_union_right
  mono₁ := embSub_strictMono subset_union_left
  mono₂ := embSub_strictMono subset_union_right
  surj := fun j => by
    have hmem : ((A ∪ B).orderIsoOfFin rfl j).1 ∈ A ∪ B := ((A ∪ B).orderIsoOfFin rfl j).2
    rcases mem_union.1 hmem with hA | hB
    · refine Or.inl ⟨(A.orderIsoOfFin rfl).symm ⟨_, hA⟩, ?_⟩
      apply (A ∪ B).orderIsoOfFin rfl |>.injective
      apply Subtype.ext
      rw [orderIso_embSub]
      simp
    · refine Or.inr ⟨(B.orderIsoOfFin rfl).symm ⟨_, hB⟩, ?_⟩
      apply (A ∪ B).orderIsoOfFin rfl |>.injective
      apply Subtype.ext
      rw [orderIso_embSub]
      simp

/-- Canonical `JointOrder3` interleaving three finite sets `A, B, C : Finset ℚ` into `A ∪ B ∪ C`. -/
noncomputable def jointOrder3OfFinsets (A B C : Finset ℚ) :
    JointOrder3 A.card B.card C.card where
  L := ⟨(A ∪ B ∪ C).card, Nat.lt_succ_of_le ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le A B) C.card))⟩
  ι₁ := embSub (subset_union_left.trans subset_union_left)
  ι₂ := embSub (subset_union_right.trans subset_union_left)
  ι₃ := embSub subset_union_right
  mono₁ := embSub_strictMono _
  mono₂ := embSub_strictMono _
  mono₃ := embSub_strictMono _
  surj := fun j => by
    have hmem : ((A ∪ B ∪ C).orderIsoOfFin rfl j).1 ∈ A ∪ B ∪ C :=
      ((A ∪ B ∪ C).orderIsoOfFin rfl j).2
    rcases mem_union.1 hmem with hAB | hC
    · rcases mem_union.1 hAB with hA | hB
      · refine Or.inl ⟨(A.orderIsoOfFin rfl).symm ⟨_, hA⟩, ?_⟩
        apply (A ∪ B ∪ C).orderIsoOfFin rfl |>.injective
        apply Subtype.ext; rw [orderIso_embSub]; simp
      · refine Or.inr (Or.inl ⟨(B.orderIsoOfFin rfl).symm ⟨_, hB⟩, ?_⟩)
        apply (A ∪ B ∪ C).orderIsoOfFin rfl |>.injective
        apply Subtype.ext; rw [orderIso_embSub]; simp
    · refine Or.inr (Or.inr ⟨(C.orderIsoOfFin rfl).symm ⟨_, hC⟩, ?_⟩)
      apply (A ∪ B ∪ C).orderIsoOfFin rfl |>.injective
      apply Subtype.ext; rw [orderIso_embSub]; simp

lemma withBot_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (WithBot.map f) := by
  intro x y hxy
  cases x <;> cases y <;> simp at hxy ⊢
  exact hf hxy

lemma withBot_map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (x : WithBot α) :
    WithBot.map g (WithBot.map f x) = WithBot.map (g ∘ f) x := by
  cases x <;> rfl

/-- Helper: `bottleneckVal` of `{s(u, v)}` on `c.bag` equals `edgeTab` for `satVerts M`. -/
lemma bottleneckVal_edge_eq_edgeTab {G : SimpleGraph V} {M : Finset (Sym2 V)} {r : V → ℚ}
    {B : Finset V} {u v : B} (huv : G.Adj u.1 v.1) (x y : B) :
    bottleneckVal G {s(u.1, v.1)} (satVerts M) r x.1 y.1 =
      edgeTab B u v
        (min (if u.1 ∈ satVerts M then ↑(r u.1) else ⊥)
          (if v.1 ∈ satVerts M then ↑(r v.1) else ⊥)) x y := by
  let w_e : WithBot ℚ := if u.1 ∈ satVerts M ∧ v.1 ∈ satVerts M then ↑(min (r u.1) (r v.1)) else ⊥
  have hw : min (if u.1 ∈ satVerts M then (r u.1 : WithBot ℚ) else ⊥)
      (if v.1 ∈ satVerts M then (r v.1 : WithBot ℚ) else ⊥) = w_e := by
    by_cases hu : u.1 ∈ satVerts M <;> by_cases hv : v.1 ∈ satVerts M <;> simp [w_e, hu, hv]
  rw [hw]
  -- Reuse the exact characterization via `reachAt_iff_bottleneckVal`.
  by_cases hxy : x = y
  · subst hxy; rw [bottleneckVal_diag]; simp [edgeTab]
  · have hxy1 : x.1 ≠ y.1 := fun eq => hxy (Subtype.ext eq)
    have hpair_iff : (x = u ∧ y = v) ∨ (x = v ∧ y = u) ↔ s(x.1, y.1) = s(u.1, v.1) := by
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
        · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
    refine withBot_rat_eq_of_le_iff fun τ => ?_
    have h1 := reachAt_iff_bottleneckVal (G := G) (E := {s(u.1, v.1)}) (S := satVerts M)
      (r := r) (τ := τ) (u := x.1) (v := y.1)
    simp only [hxy1, false_or] at h1
    rw [← h1]
    constructor
    · intro hr
      have hstep : ∀ a b, a ≠ b → ReachAt G {s(u.1, v.1)} (satVerts M) r τ a b →
          s(a, b) = s(u.1, v.1) ∧ u.1 ∈ satVerts M ∧ v.1 ∈ satVerts M ∧
            τ ≤ r u.1 ∧ τ ≤ r v.1 := by
        intro a b hab hr'
        induction hr' with
        | refl => exact False.elim (hab rfl)
        | @tail p q _ hpq ih =>
          have hpqe : s(p, q) = s(u.1, v.1) := Set.mem_singleton_iff.1 hpq.2.2.1
          have huv_ok : u.1 ∈ satVerts M ∧ v.1 ∈ satVerts M ∧ τ ≤ r u.1 ∧ τ ≤ r v.1 := by
            rcases Sym2.eq_iff.1 hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hpq.1, hpq.2.1, hpq.2.2.2.2.1, hpq.2.2.2.2.2⟩
            · exact ⟨hpq.2.1, hpq.1, hpq.2.2.2.2.2, hpq.2.2.2.2.1⟩
          by_cases hap : a = p
          · subst hap; exact ⟨hpqe, huv_ok⟩
          · have ⟨hpe, _⟩ := ih hap
            rcases Sym2.eq_iff.1 (hpe.trans hpqe.symm) with ⟨_, hq⟩ | ⟨hq, _⟩
            · exact False.elim (hpq.2.2.2.1.ne hq)
            · exact False.elim (hab hq)
      have ⟨hpe, huS, hvS, hru, hrv⟩ := hstep x.1 y.1 hxy1 hr
      have hcond := hpair_iff.2 hpe
      simp only [edgeTab, hxy, ↓reduceIte, hcond, w_e, huS, hvS, and_self]
      exact WithBot.coe_le_coe.2 (le_min hru hrv)
    · intro hle
      by_cases hcond : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · simp only [edgeTab, hxy, ↓reduceIte, hcond] at hle
        by_cases huvS : u.1 ∈ satVerts M ∧ v.1 ∈ satVerts M
        · simp only [w_e, huvS, and_self, ↓reduceIte] at hle
          have hmin := WithBot.coe_le_coe.1 hle
          rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .single ⟨huvS.1, huvS.2, Set.mem_singleton _, huv,
              hmin.trans (min_le_left _ _), hmin.trans (min_le_right _ _)⟩
          · exact .single ⟨huvS.2, huvS.1, by rw [Sym2.eq_swap]; exact Set.mem_singleton _,
              huv.symm, hmin.trans (min_le_right _ _), hmin.trans (min_le_left _ _)⟩
        · simp only [w_e, huvS, ↓reduceIte] at hle
          exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)
      · simp only [edgeTab, hxy, ↓reduceIte, hcond] at hle
        exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)

/-- Helper: `activeRats` is monotone in the bag when edge sets are unchanged. -/
lemma activeRats_mono_bag {G : SimpleGraph V} {M : Finset (Sym2 V)} {r : V → ℚ}
    {B₁ B₂ : Finset V} (hB : B₁ ⊆ B₂) (E_in E_out : Set (Sym2 V)) :
    activeRats G M r B₁ E_in E_out ⊆ activeRats G M r B₂ E_in E_out := by
  classical
  intro q hq
  unfold activeRats at hq ⊢
  rcases mem_union.1 hq with h1 | hout
  · rcases mem_union.1 h1 with hr | hin
    · obtain ⟨u, _, hu⟩ := mem_biUnion.1 hr
      exact mem_union_left _ (mem_union_left _
        (mem_biUnion.2 ⟨⟨u.1, hB u.2⟩, mem_univ _, hu⟩))
    · obtain ⟨i, j, hij⟩ := mem_tableFinVals.1 hin
      let e₁ := Fintype.equivFinOfCardEq (Fintype.card_coe B₁)
      let e₂ := Fintype.equivFinOfCardEq (Fintype.card_coe B₂)
      refine mem_union_left _ (mem_union_right _ (mem_tableFinVals.2
        ⟨e₂ ⟨(e₁.symm i).1, hB (e₁.symm i).2⟩, e₂ ⟨(e₁.symm j).1, hB (e₁.symm j).2⟩, ?_⟩))
      simpa only [e₂, Equiv.symm_apply_apply] using hij
  · obtain ⟨i, j, hij⟩ := mem_tableFinVals.1 hout
    let e₁ := Fintype.equivFinOfCardEq (Fintype.card_coe B₁)
    let e₂ := Fintype.equivFinOfCardEq (Fintype.card_coe B₂)
    refine mem_union_right _ (mem_tableFinVals.2
      ⟨e₂ ⟨(e₁.symm i).1, hB (e₁.symm i).2⟩, e₂ ⟨(e₁.symm j).1, hB (e₁.symm j).2⟩, ?_⟩)
    simpa only [e₂, Equiv.symm_apply_apply] using hij

/-- Canonical `JointOrder3` at a join node projecting a global rank function `r`. -/
noncomputable def projJoinOrder3 (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (a b : NiceTD V) (E_out : Set (Sym2 V)) (hbag : a.bag = b.bag) :
    JointOrder3
      (projState G M r (NiceTD.join a b) E_out).numLevels
      (projState G M r a (E_out ∪ ↑b.introEdges)).numLevels
      ((projState G M r b (E_out ∪ ↑a.introEdges)).cast hbag.symm).numLevels :=
  let A_p := activeRats G M r a.bag (↑(a.introEdges ∪ b.introEdges)) E_out
  let A_a := activeRats G M r a.bag (↑a.introEdges) (E_out ∪ ↑b.introEdges)
  let A_b := activeRats G M r b.bag (↑b.introEdges) (E_out ∪ ↑a.introEdges)
  let hLp_eq : (projState G M r (NiceTD.join a b) E_out).numLevels = A_p.card := rfl
  let hLa_eq : (projState G M r a (E_out ∪ ↑b.introEdges)).numLevels = A_a.card := rfl
  let hLb_eq : ((projState G M r b (E_out ∪ ↑a.introEdges)).cast hbag.symm).numLevels = A_b.card :=
    BagState.cast_numLevels hbag.symm (projState G M r b (E_out ∪ ↑a.introEdges))
  let jo0 := jointOrder3OfFinsets A_p A_a A_b
  { L := ⟨jo0.L.val, by have := jo0.L.isLt; omega⟩
    ι₁ := jo0.ι₁ ∘ Fin.cast hLp_eq
    ι₂ := jo0.ι₂ ∘ Fin.cast hLa_eq
    ι₃ := jo0.ι₃ ∘ Fin.cast hLb_eq
    mono₁ := jo0.mono₁.comp (fun _ _ h => h)
    mono₂ := jo0.mono₂.comp (fun _ _ h => h)
    mono₃ := jo0.mono₃.comp (fun _ _ h => h)
    surj := fun j => by
      rcases jo0.surj j with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨i.cast hLp_eq.symm, by simpa using hi⟩
      · exact Or.inr (Or.inl ⟨i.cast hLa_eq.symm, by simpa using hi⟩)
      · exact Or.inr (Or.inr ⟨i.cast hLb_eq.symm, by simpa using hi⟩) }

/-- Projected states satisfy `IntroVStep` along the canonical active-value inclusion. -/
theorem projState_introVStep {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    {v : V} {c : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : NiceTD.SubtreeValid G t (NiceTD.introV v c)) :
    IntroVStep v (projState G M r (NiceTD.introV v c) E_out) (projState G M r c E_out)
      (embSub (activeRats_mono_bag (G := G) (M := M) (r := r) (subset_insert v c.bag)
        (↑c.introEdges) E_out)) := by
  let s_p : BagState (insert v c.bag) := projState G M r (NiceTD.introV v c) E_out
  let s_c : BagState c.bag := projState G M r c E_out
  let hA_sub := activeRats_mono_bag (G := G) (M := M) (r := r) (subset_insert v c.bag)
    (↑c.introEdges) E_out
  let ι : Fin s_c.numLevels → Fin s_p.numLevels := embSub hA_sub
  let φ_p : Fin s_p.numLevels → ℚ := projPhi G M r (NiceTD.introV v c) E_out
  have hφ_p : StrictMono φ_p := projPhi_strictMono G M r (NiceTD.introV v c) E_out
  have hφ_inj : Function.Injective (WithBot.map φ_p) := withBot_map_injective hφ_p.injective
  have hcomp : φ_p ∘ ι = projPhi G M r c E_out :=
    funext fun i => orderIso_embSub hA_sub i
  refine ⟨embSub_strictMono hA_sub, ?_, ?_, ?_, ?_⟩
  · change decide (v ∈ satVerts (M ∩ c.introEdges)) = false
    refine decide_eq_false fun hvM => ?_
    obtain ⟨e, he, hve⟩ := mem_satVerts.1 hvM
    induction e using Sym2.ind with
    | _ a b =>
      have ⟨ha, hb⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2 (mem_inter.1 he).2
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact hsub.1 ha
      · exact hsub.1 hb
  · intro x
    apply hφ_inj
    have hm : WithBot.map φ_p (s_p.inTab ⟨v, mem_insert_self v c.bag⟩ x) =
        bottleneckVal G (↑c.introEdges) (satVerts M) r v x.1 :=
      projState_map_inTab G M r (NiceTD.introV v c) E_out ⟨v, mem_insert_self v c.bag⟩ x
    rw [hm]
    change bottleneckVal G (↑c.introEdges) (satVerts M) r v x.1 = ⊥
    by_cases hvx : v = x.1
    · rw [← hvx, bottleneckVal_diag]
    · cases hb : bottleneckVal G (↑c.introEdges) (satVerts M) r v x.1 with
      | bot => rfl
      | coe q =>
        have hreach : ReachAt G (↑c.introEdges) (satVerts M) r q v x.1 :=
          reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hb.symm))
        have hstep' : ∀ a b, a ≠ b → ReachAt G (↑c.introEdges) (satVerts M) r q a b →
            a ∈ c.allVerts := by
          intro a b hab hr
          induction hr with
          | refl => exact False.elim (hab rfl)
          | @tail p z _ hpz ih' =>
            by_cases hap : a = p
            · subst hap; exact (NiceTD.endpoints_mem_allVerts hsub.2.2 hpz.2.2.1).1
            · exact ih' hap
        exact False.elim (hsub.1 (hstep' v x.1 hvx hreach))
  · intro u
    refine ⟨rfl, rfl, hφ_inj ?_⟩
    have h1 : WithBot.map φ_p (s_p.rank ⟨u.1, mem_insert_of_mem u.2⟩) =
        if u.1 ∈ satVerts M then ↑(r u.1) else ⊥ :=
      projState_map_rank G M r (NiceTD.introV v c) E_out ⟨u.1, mem_insert_of_mem u.2⟩
    have h2 : WithBot.map φ_p (WithBot.map ι (s_c.rank u)) =
        if u.1 ∈ satVerts M then ↑(r u.1) else ⊥ := by
      rw [withBot_map_comp, hcomp]; exact projState_map_rank G M r c E_out u
    exact h1.trans h2.symm
  · intro u x
    refine ⟨hφ_inj ?_, hφ_inj ?_⟩
    · have h1 : WithBot.map φ_p
          (s_p.inTab ⟨u.1, mem_insert_of_mem u.2⟩ ⟨x.1, mem_insert_of_mem x.2⟩) =
          bottleneckVal G (↑c.introEdges) (satVerts M) r u.1 x.1 :=
        projState_map_inTab G M r (NiceTD.introV v c) E_out
          ⟨u.1, mem_insert_of_mem u.2⟩ ⟨x.1, mem_insert_of_mem x.2⟩
      have h2 : WithBot.map φ_p (WithBot.map ι (s_c.inTab u x)) =
          bottleneckVal G (↑c.introEdges) (satVerts M) r u.1 x.1 := by
        rw [withBot_map_comp, hcomp]; exact projState_map_inTab G M r c E_out u x
      exact h1.trans h2.symm
    · have h1 : WithBot.map φ_p
          (s_p.outTab ⟨u.1, mem_insert_of_mem u.2⟩ ⟨x.1, mem_insert_of_mem x.2⟩) =
          bottleneckVal G E_out (satVerts M) r u.1 x.1 :=
        projState_map_outTab G M r (NiceTD.introV v c) E_out
          ⟨u.1, mem_insert_of_mem u.2⟩ ⟨x.1, mem_insert_of_mem x.2⟩
      have h2 : WithBot.map φ_p (WithBot.map ι (s_c.outTab u x)) =
          bottleneckVal G E_out (satVerts M) r u.1 x.1 := by
        rw [withBot_map_comp, hcomp]; exact projState_map_outTab G M r c E_out u x
      exact h1.trans h2.symm

/-- Projected states satisfy `ForgetVStep` along the canonical active-value inclusion. -/
theorem projState_forgetVStep {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) {v : V} {c : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : NiceTD.SubtreeValid G t (NiceTD.forgetV v c))
    (hctx : NiceTD.CtxValid G (NiceTD.forgetV v c) E_out)
    (hpart : (↑(NiceTD.forgetV v c).introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet) :
    ForgetVStep v hsub.1 (projState G M r (NiceTD.forgetV v c) E_out) (projState G M r c E_out)
      (embSub (activeRats_mono_bag (G := G) (M := M) (r := r) (erase_subset v c.bag)
        (↑c.introEdges) E_out)) := by
  let s_p : BagState (c.bag.erase v) := projState G M r (NiceTD.forgetV v c) E_out
  let s_c : BagState c.bag := projState G M r c E_out
  let hA_sub := activeRats_mono_bag (G := G) (M := M) (r := r) (erase_subset v c.bag)
    (↑c.introEdges) E_out
  let ι : Fin s_p.numLevels → Fin s_c.numLevels := embSub hA_sub
  have hφ_c := projPhi_strictMono G M r c E_out
  have hφ_inj : Function.Injective (WithBot.map (projPhi G M r c E_out)) :=
    withBot_map_injective hφ_c.injective
  have hcomp : projPhi G M r c E_out ∘ ι = projPhi G M r (NiceTD.forgetV v c) E_out :=
    funext fun i => orderIso_embSub hA_sub i
  refine ⟨embSub_strictMono hA_sub, ?_, ?_, ?_, ?_⟩
  · intro hsat
    have hvM : v ∈ satVerts M := of_decide_eq_true hsat
    obtain ⟨u, huvM, -⟩ := hcert.1.exists_partner hvM
    have huvE : s(v, u) ∈ G.edgeSet := hcert.1.1 s(v, u) huvM
    rw [← hpart] at huvE
    rcases huvE with hinE | houtE
    · exact decide_eq_true (mem_satVerts.2 ⟨s(v, u), mem_inter.2 ⟨huvM, hinE⟩, by simp⟩)
    · exact False.elim (NiceTD.forgetV_no_outside_edge hsub hctx u houtE)
  · intro x
    apply hφ_inj
    rw [projState_map_outTab, WithBot.map_bot]
    by_cases hvx : v = x.1
    · rw [← hvx, bottleneckVal_diag]
    · cases hb : bottleneckVal G E_out (satVerts M) r v x.1 with
      | bot => rfl
      | coe q =>
        have hreach : ReachAt G E_out (satVerts M) r q v x.1 :=
          reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hb.symm))
        have hstep' : ∀ a b, a ≠ b → ReachAt G E_out (satVerts M) r q a b →
            ∃ w, s(a, w) ∈ E_out := by
          intro a b hab hr
          induction hr with
          | refl => exact False.elim (hab rfl)
          | @tail p z _ hpz ih' =>
            by_cases hap : a = p
            · subst hap; exact ⟨z, hpz.2.2.1⟩
            · exact ih' hap
        obtain ⟨w, hw⟩ := hstep' v x.1 hvx hreach
        exact False.elim (NiceTD.forgetV_no_outside_edge hsub hctx w hw)
  · intro u
    refine ⟨rfl, rfl, hφ_inj ?_⟩
    change WithBot.map (projPhi G M r c E_out) (s_c.rank ⟨u.1, erase_subset v c.bag u.2⟩) =
      WithBot.map (projPhi G M r c E_out) (WithBot.map ι (s_p.rank u))
    rw [withBot_map_comp, hcomp]
    exact (projState_map_rank G M r c E_out ⟨u.1, erase_subset v c.bag u.2⟩).trans
      (projState_map_rank G M r (NiceTD.forgetV v c) E_out u).symm
  · intro u x
    refine ⟨hφ_inj ?_, hφ_inj ?_⟩
    · change WithBot.map (projPhi G M r c E_out)
        (s_c.inTab ⟨u.1, erase_subset v c.bag u.2⟩ ⟨x.1, erase_subset v c.bag x.2⟩) =
        WithBot.map (projPhi G M r c E_out) (WithBot.map ι (s_p.inTab u x))
      rw [withBot_map_comp, hcomp]
      exact (projState_map_inTab G M r c E_out
        ⟨u.1, erase_subset v c.bag u.2⟩ ⟨x.1, erase_subset v c.bag x.2⟩).trans
        (projState_map_inTab G M r (NiceTD.forgetV v c) E_out u x).symm
    · change WithBot.map (projPhi G M r c E_out)
        (s_c.outTab ⟨u.1, erase_subset v c.bag u.2⟩ ⟨x.1, erase_subset v c.bag x.2⟩) =
        WithBot.map (projPhi G M r c E_out) (WithBot.map ι (s_p.outTab u x))
      rw [withBot_map_comp, hcomp]
      exact (projState_map_outTab G M r c E_out
        ⟨u.1, erase_subset v c.bag u.2⟩ ⟨x.1, erase_subset v c.bag x.2⟩).trans
        (projState_map_outTab G M r (NiceTD.forgetV v c) E_out u x).symm

/-- Projected states satisfy `IntroEStep` with `pick = decide (s(u, v) ∈ M)` along the canonical
joint ordering of the parent and child active value sets. -/
theorem projState_introEStep {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) {u v : V} {c : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : NiceTD.SubtreeValid G t (NiceTD.introE u v c))
    (hctx : NiceTD.CtxValid G (NiceTD.introE u v c) E_out)
    (hpart : (↑(NiceTD.introE u v c).introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet) :
    IntroEStep ⟨u, hsub.2.1⟩ ⟨v, hsub.2.2.1⟩ (decide (s(u, v) ∈ M))
      (projState G M r (NiceTD.introE u v c) E_out)
      (projState G M r c (insert s(u, v) E_out))
      (jointOrder2OfFinsets
        (activeRats G M r c.bag (↑(insert s(u, v) c.introEdges)) E_out)
        (activeRats G M r c.bag (↑c.introEdges) (insert s(u, v) E_out))) := by
  let s_p : BagState c.bag := projState G M r (NiceTD.introE u v c) E_out
  let s_c : BagState c.bag := projState G M r c (insert s(u, v) E_out)
  let A_p := activeRats G M r c.bag (↑(insert s(u, v) c.introEdges)) E_out
  let A_c := activeRats G M r c.bag (↑c.introEdges) (insert s(u, v) E_out)
  let jo : JointOrder2 s_p.numLevels s_c.numLevels := jointOrder2OfFinsets A_p A_c
  let φ_J : Fin jo.L.val → ℚ := fun j => ((A_p ∪ A_c).orderIsoOfFin rfl j).1
  have hφ_J : StrictMono φ_J := fun _ _ h => ((A_p ∪ A_c).orderIsoOfFin rfl).strictMono h
  have hφ_inj : Function.Injective (WithBot.map φ_J) := withBot_map_injective hφ_J.injective
  have hcomp_p : φ_J ∘ jo.ι₁ = projPhi G M r (NiceTD.introE u v c) E_out :=
    funext fun i => orderIso_embSub subset_union_left i
  have hcomp_c : φ_J ∘ jo.ι₂ = projPhi G M r c (insert s(u, v) E_out) :=
    funext fun i => orderIso_embSub subset_union_right i
  have hmap_sp_r : ∀ a : c.bag, WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.rank a)) =
      if a.1 ∈ satVerts M then ↑(r a.1) else ⊥ := fun a => by
    rw [withBot_map_comp, hcomp_p]
    exact projState_map_rank G M r (NiceTD.introE u v c) E_out a
  have hmap_sc_r : ∀ a : c.bag, WithBot.map φ_J (WithBot.map jo.ι₂ (s_c.rank a)) =
      if a.1 ∈ satVerts M then ↑(r a.1) else ⊥ := fun a => by
    rw [withBot_map_comp, hcomp_c]
    exact projState_map_rank G M r c (insert s(u, v) E_out) a
  have hmap_sp_in : ∀ a b : c.bag, WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.inTab a b)) =
      bottleneckVal G (↑(insert s(u, v) c.introEdges)) (satVerts M) r a.1 b.1 := fun a b => by
    rw [withBot_map_comp, hcomp_p]
    exact projState_map_inTab G M r (NiceTD.introE u v c) E_out a b
  have hmap_sc_in : ∀ a b : c.bag, WithBot.map φ_J (WithBot.map jo.ι₂ (s_c.inTab a b)) =
      bottleneckVal G (↑c.introEdges) (satVerts M) r a.1 b.1 := fun a b => by
    rw [withBot_map_comp, hcomp_c]
    exact projState_map_inTab G M r c (insert s(u, v) E_out) a b
  have hmap_sp_out : ∀ a b : c.bag, WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.outTab a b)) =
      bottleneckVal G E_out (satVerts M) r a.1 b.1 := fun a b => by
    rw [withBot_map_comp, hcomp_p]
    exact projState_map_outTab G M r (NiceTD.introE u v c) E_out a b
  have hmap_sc_out : ∀ a b : c.bag, WithBot.map φ_J (WithBot.map jo.ι₂ (s_c.outTab a b)) =
      bottleneckVal G (insert s(u, v) E_out) (satVerts M) r a.1 b.1 := fun a b => by
    rw [withBot_map_comp, hcomp_c]
    exact projState_map_outTab G M r c (insert s(u, v) E_out) a b
  let uB : c.bag := ⟨u, hsub.2.1⟩
  let vB : c.bag := ⟨v, hsub.2.2.1⟩
  have hsep_e : ∀ {E' : Set (Sym2 V)} {a b z : V}, s(a, b) ∈ E' →
      s(b, z) ∈ ({s(u, v)} : Set (Sym2 V)) → b ∈ c.bag := by
    intro E' a b z _ hbz
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hbz) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hsub.2.1
    · exact hsub.2.2.1
  have hin_eq : (fun x y : c.bag => WithBot.map jo.ι₁ (s_p.inTab x y)) =
      mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
        (edgeTab c.bag uB vB (min (WithBot.map jo.ι₁ (s_p.rank uB))
          (WithBot.map jo.ι₁ (s_p.rank vB)))) := by
    funext x y
    apply hφ_inj
    rw [hmap_sp_in x y, ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
    have hunion : (↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) =
        (↑c.introEdges : Set (Sym2 V)) ∪ {s(u, v)} := by ext e; simp
    rw [hunion, bottleneckVal_union_eq_mmJoinList hsep_e x.2 y.2]
    refine mmJoinList_bag_eq_mmJoinBag c.bag _ _ _ _ (fun a b => (hmap_sc_in a b).symm) ?_ x y
    intro a b
    rw [edgeTab_map, (withBot_map_mono hφ_J.monotone).map_min, hmap_sp_r uB, hmap_sp_r vB]
    exact bottleneckVal_edge_eq_edgeTab (u := uB) (v := vB) hsub.1 a b
  have hout_eq : (fun x y : c.bag => WithBot.map jo.ι₂ (s_c.outTab x y)) =
      mmJoinBag c.bag (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y))
        (edgeTab c.bag uB vB (min (WithBot.map jo.ι₁ (s_p.rank uB))
          (WithBot.map jo.ι₁ (s_p.rank vB)))) := by
    funext x y
    apply hφ_inj
    rw [hmap_sc_out x y, ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
    have hunion : insert s(u, v) E_out = E_out ∪ {s(u, v)} := by ext e; simp
    rw [hunion, bottleneckVal_union_eq_mmJoinList hsep_e x.2 y.2]
    refine mmJoinList_bag_eq_mmJoinBag c.bag _ _ _ _ (fun a b => (hmap_sp_out a b).symm) ?_ x y
    intro a b
    rw [edgeTab_map, (withBot_map_mono hφ_J.monotone).map_min, hmap_sp_r uB, hmap_sp_r vB]
    exact bottleneckVal_edge_eq_edgeTab (u := uB) (v := vB) hsub.1 a b
  have hvertex : ∀ x : c.bag, s_p.sat x = s_c.sat x ∧
      WithBot.map jo.ι₁ (s_p.rank x) = WithBot.map jo.ι₂ (s_c.rank x) := fun x =>
    ⟨rfl, hφ_inj ((hmap_sp_r x).trans (hmap_sc_r x).symm)⟩
  by_cases huvM : s(u, v) ∈ M
  · simp only [decide_eq_true huvM]
    refine ⟨hvertex, hin_eq, hout_eq, ?_⟩
    simp only [↓reduceIte]
    have huM : u ∈ satVerts M := mem_satVerts.2 ⟨s(u, v), huvM, by simp⟩
    have hvM : v ∈ satVerts M := mem_satVerts.2 ⟨s(u, v), huvM, by simp⟩
    have hnot_in_c : s(u, v) ∉ M ∩ c.introEdges := fun h => hsub.2.2.2.1 (mem_inter.1 h).2
    have hu_unm : u ∉ satVerts (M ∩ c.introEdges) := by
      intro h
      obtain ⟨e, he, hue⟩ := mem_satVerts.1 h
      have heq : e = s(u, v) := by
        by_contra hne
        exact hcert.1.2 e (mem_inter.1 he).1 s(u, v) huvM hne u hue (by simp)
      exact hnot_in_c (heq ▸ he)
    have hv_unm : v ∉ satVerts (M ∩ c.introEdges) := by
      intro h
      obtain ⟨e, he, hve⟩ := mem_satVerts.1 h
      have heq : e = s(u, v) := by
        by_contra hne
        exact hcert.1.2 e (mem_inter.1 he).1 s(u, v) huvM hne v hve (by simp)
      exact hnot_in_c (heq ▸ he)
    have hφ_c_inj : Function.Injective (WithBot.map (projPhi G M r c (insert s(u, v) E_out))) :=
      withBot_map_injective (projPhi_strictMono G M r c (insert s(u, v) E_out)).injective
    refine ⟨decide_eq_true huM, decide_eq_true hvM, decide_eq_false hu_unm,
      decide_eq_false hv_unm, ?_, ?_, ?_⟩
    · apply hφ_c_inj
      rw [projState_map_rank, projState_map_rank]
      simp only [huM, hvM, ↓reduceIte, hcert.2.1 u v huvM]
    · have hbridge_rat : bottleneckVal G (G.edgeSet \ {s(u, v)}) (satVerts M) r u v <
          (r u : WithBot ℚ) := by
        by_contra hnot
        have hle : (r u : WithBot ℚ) ≤
            bottleneckVal G (G.edgeSet \ {s(u, v)}) (satVerts M) r u v :=
          le_of_not_gt hnot
        exact hcert.2.2 u v huvM (reachAt_iff_bottleneckVal.2 (Or.inr hle))
      have hdiff_eq : G.edgeSet \ {s(u, v)} = (↑c.introEdges : Set (Sym2 V)) ∪ E_out := by
        rw [← hpart]
        ext e
        simp only [NiceTD.introEdges, coe_insert, Set.mem_sdiff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        have hnot_out : s(u, v) ∉ E_out :=
          Set.disjoint_left.1 hctx.disjoint_intro (mem_insert_self s(u, v) c.introEdges)
        constructor
        · rintro ⟨(rfl | hec) | heo, hne⟩
          · exact False.elim (hne rfl)
          · exact Or.inl hec
          · exact Or.inr heo
        · rintro (hec | heo)
          · exact ⟨Or.inl (Or.inr hec), fun h => hsub.2.2.2.1 (h ▸ hec)⟩
          · exact ⟨Or.inr heo, fun h => hnot_out (h ▸ heo)⟩
      have hsep_co : ∀ {a b z : V}, s(a, b) ∈ (↑c.introEdges : Set (Sym2 V)) →
          s(b, z) ∈ E_out → b ∈ c.bag :=
        fun hab hbz => hctx.boundary _ _ hbz (NiceTD.endpoints_mem_allVerts hsub.2.2.2.2 hab).2
      have hjoin_eq : WithBot.map φ_J
          (mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
            (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)) uB vB) =
          bottleneckVal G (G.edgeSet \ {s(u, v)}) (satVerts M) r u v := by
        rw [hdiff_eq, bottleneckVal_union_eq_mmJoinList hsep_co uB.2 vB.2,
          ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
        symm
        exact mmJoinList_bag_eq_mmJoinBag c.bag _ _ _ _
          (fun a b => (hmap_sc_in a b).symm) (fun a b => (hmap_sp_out a b).symm) uB vB
      have hrank_map :
          WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.rank uB)) = (r u : WithBot ℚ) := by
        rw [hmap_sp_r uB]; simp [uB, huM]
      rw [← hjoin_eq, ← hrank_map] at hbridge_rat
      cases h1 : mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
          (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)) uB vB with
      | bot =>
        cases h2 : WithBot.map jo.ι₁ (s_p.rank uB) with
        | bot => rw [h1, h2] at hbridge_rat; exact False.elim ((lt_irrefl _) hbridge_rat)
        | coe j => exact WithBot.bot_lt_coe j
      | coe i =>
        cases h2 : WithBot.map jo.ι₁ (s_p.rank uB) with
        | bot => rw [h1, h2] at hbridge_rat; exact False.elim (not_lt_bot hbridge_rat)
        | coe j =>
          rw [h1, h2, WithBot.map_coe, WithBot.map_coe] at hbridge_rat
          exact WithBot.coe_lt_coe.2 (hφ_J.lt_iff_lt.1 (WithBot.coe_lt_coe.1 hbridge_rat))
    · intro x
      change decide (x.1 ∈ satVerts (M ∩ insert s(u, v) c.introEdges)) =
        (decide (x.1 ∈ satVerts (M ∩ c.introEdges)) || decide (x = uB ∨ x = vB))
      have hM_eq : M ∩ insert s(u, v) c.introEdges = insert s(u, v) (M ∩ c.introEdges) := by
        ext e; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨heM, rfl | hec⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨heM, hec⟩
        · rintro (rfl | ⟨heM, hec⟩)
          · exact ⟨huvM, Or.inl rfl⟩
          · exact ⟨heM, Or.inr hec⟩
      rw [hM_eq]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, mem_satVerts, mem_insert, Subtype.ext_iff,
        uB, vB]
      constructor
      · rintro ⟨e, rfl | he, hxe⟩
        · exact Or.inr (Sym2.mem_iff.1 hxe)
        · exact Or.inl ⟨e, he, hxe⟩
      · rintro (⟨e, he, hxe⟩ | (hxu | hxv))
        · exact ⟨e, Or.inr he, hxe⟩
        · exact ⟨s(u, v), Or.inl rfl, hxu ▸ Sym2.mem_mk_left u v⟩
        · exact ⟨s(u, v), Or.inl rfl, hxv ▸ Sym2.mem_mk_right u v⟩
  · simp only [decide_eq_false huvM]
    have hM_eq : M ∩ (NiceTD.introE u v c).introEdges = M ∩ c.introEdges := by
      ext e; simp only [NiceTD.introEdges, mem_inter, mem_insert]
      constructor
      · rintro ⟨heM, rfl | hec⟩
        · exact False.elim (huvM heM)
        · exact ⟨heM, hec⟩
      · rintro ⟨heM, hec⟩
        exact ⟨heM, Or.inr hec⟩
    refine ⟨hvertex, hin_eq, hout_eq, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    funext x
    change decide (x.1 ∈ satVerts (M ∩ (NiceTD.introE u v c).introEdges)) =
      decide (x.1 ∈ satVerts (M ∩ c.introEdges))
    rw [hM_eq]

/-- Projected states satisfy `JoinStep` along `projJoinOrder3`. -/
theorem projState_joinStep {G : SimpleGraph V} {t : ℕ} {M : Finset (Sym2 V)} {r : V → ℚ}
    (hcert : IsRankCert G M r) {a b : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : NiceTD.SubtreeValid G t (NiceTD.join a b))
    (hctx : NiceTD.CtxValid G (NiceTD.join a b) E_out) :
    JoinStep
      (projState G M r (NiceTD.join a b) E_out)
      (projState G M r a (E_out ∪ ↑b.introEdges))
      ((projState G M r b (E_out ∪ ↑a.introEdges)).cast hsub.1.symm)
      (projJoinOrder3 G M r a b E_out hsub.1) := by
  let s_p : BagState a.bag := projState G M r (NiceTD.join a b) E_out
  let s_a : BagState a.bag := projState G M r a (E_out ∪ ↑b.introEdges)
  let s_b : BagState b.bag := projState G M r b (E_out ∪ ↑a.introEdges)
  let s_b' : BagState a.bag := s_b.cast hsub.1.symm
  let A_p := activeRats G M r a.bag (↑(a.introEdges ∪ b.introEdges)) E_out
  let A_a := activeRats G M r a.bag (↑a.introEdges) (E_out ∪ ↑b.introEdges)
  let A_b := activeRats G M r b.bag (↑b.introEdges) (E_out ∪ ↑a.introEdges)
  have hLp_eq : s_p.numLevels = A_p.card := rfl
  have hLa_eq : s_a.numLevels = A_a.card := rfl
  have hLb_eq : s_b'.numLevels = A_b.card := BagState.cast_numLevels hsub.1.symm s_b
  let jo : JointOrder3 s_p.numLevels s_a.numLevels s_b'.numLevels :=
    projJoinOrder3 G M r a b E_out hsub.1
  let φ_J : Fin jo.L.val → ℚ := fun j => ((A_p ∪ A_a ∪ A_b).orderIsoOfFin rfl j).1
  have hφ_J : StrictMono φ_J := fun _ _ h => ((A_p ∪ A_a ∪ A_b).orderIsoOfFin rfl).strictMono h
  have hφ_inj : Function.Injective (WithBot.map φ_J) := withBot_map_injective hφ_J.injective
  have hsub_p : A_p ⊆ A_p ∪ A_a ∪ A_b := subset_union_left.trans subset_union_left
  have hsub_a : A_a ⊆ A_p ∪ A_a ∪ A_b := subset_union_right.trans subset_union_left
  have hsub_b : A_b ⊆ A_p ∪ A_a ∪ A_b := subset_union_right
  have hcomp_p : φ_J ∘ jo.ι₁ = projPhi G M r (NiceTD.join a b) E_out :=
    funext fun i => orderIso_embSub hsub_p (i.cast hLp_eq)
  have hcomp_a : φ_J ∘ jo.ι₂ = projPhi G M r a (E_out ∪ ↑b.introEdges) :=
    funext fun i => orderIso_embSub hsub_a (i.cast hLa_eq)
  have hcomp_b : φ_J ∘ jo.ι₃ = projPhi G M r b (E_out ∪ ↑a.introEdges) ∘ Fin.cast hLb_eq :=
    funext fun i => orderIso_embSub hsub_b (i.cast hLb_eq)
  have hmap_sp_r : ∀ u : a.bag, WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.rank u)) =
      if u.1 ∈ satVerts M then ↑(r u.1) else ⊥ := fun u => by
    rw [withBot_map_comp, hcomp_p]; exact projState_map_rank G M r (NiceTD.join a b) E_out u
  have hmap_sa_r : ∀ u : a.bag, WithBot.map φ_J (WithBot.map jo.ι₂ (s_a.rank u)) =
      if u.1 ∈ satVerts M then ↑(r u.1) else ⊥ := fun u => by
    rw [withBot_map_comp, hcomp_a]; exact projState_map_rank G M r a (E_out ∪ ↑b.introEdges) u
  have hmap_sp_in : ∀ u v : a.bag, WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.inTab u v)) =
      bottleneckVal G (↑(a.introEdges ∪ b.introEdges)) (satVerts M) r u.1 v.1 := fun u v => by
    rw [withBot_map_comp, hcomp_p]; exact projState_map_inTab G M r (NiceTD.join a b) E_out u v
  have hmap_sa_in : ∀ u v : a.bag, WithBot.map φ_J (WithBot.map jo.ι₂ (s_a.inTab u v)) =
      bottleneckVal G (↑a.introEdges) (satVerts M) r u.1 v.1 := fun u v => by
    rw [withBot_map_comp, hcomp_a]; exact projState_map_inTab G M r a (E_out ∪ ↑b.introEdges) u v
  have hmap_sp_out : ∀ u v : a.bag, WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.outTab u v)) =
      bottleneckVal G E_out (satVerts M) r u.1 v.1 := fun u v => by
    rw [withBot_map_comp, hcomp_p]; exact projState_map_outTab G M r (NiceTD.join a b) E_out u v
  have hmap_sa_out : ∀ u v : a.bag, WithBot.map φ_J (WithBot.map jo.ι₂ (s_a.outTab u v)) =
      bottleneckVal G (E_out ∪ ↑b.introEdges) (satVerts M) r u.1 v.1 := fun u v => by
    rw [withBot_map_comp, hcomp_a]; exact projState_map_outTab G M r a (E_out ∪ ↑b.introEdges) u v
  have hmap_sb_rank : ∀ u : a.bag,
      WithBot.map φ_J (WithBot.map jo.ι₃ (s_b'.rank u)) =
        if u.1 ∈ satVerts M then ↑(r u.1) else ⊥ := by
    intro u
    rw [withBot_map_comp, hcomp_b, ← withBot_map_comp, BagState.cast_rank]
    exact projState_map_rank G M r b (E_out ∪ ↑a.introEdges) ⟨u.1, hsub.1 ▸ u.2⟩
  have hmap_sb_in : ∀ u v : a.bag,
      WithBot.map φ_J (WithBot.map jo.ι₃ (s_b'.inTab u v)) =
        bottleneckVal G (↑b.introEdges) (satVerts M) r u.1 v.1 := by
    intro u v
    rw [withBot_map_comp, hcomp_b, ← withBot_map_comp, BagState.cast_inTab]
    exact projState_map_inTab G M r b (E_out ∪ ↑a.introEdges)
      ⟨u.1, hsub.1 ▸ u.2⟩ ⟨v.1, hsub.1 ▸ v.2⟩
  have hmap_sb_out : ∀ u v : a.bag,
      WithBot.map φ_J (WithBot.map jo.ι₃ (s_b'.outTab u v)) =
        bottleneckVal G (E_out ∪ ↑a.introEdges) (satVerts M) r u.1 v.1 := by
    intro u v
    rw [withBot_map_comp, hcomp_b, ← withBot_map_comp, BagState.cast_outTab]
    exact projState_map_outTab G M r b (E_out ∪ ↑a.introEdges)
      ⟨u.1, hsub.1 ▸ u.2⟩ ⟨v.1, hsub.1 ▸ v.2⟩
  change JoinStep s_p s_a s_b' jo
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hsp_sat : s_p.sat x = decide (x.1 ∈ satVerts M) := rfl
    have hsa_sat : s_a.sat x = decide (x.1 ∈ satVerts M) := rfl
    have hsb_sat : s_b'.sat x = decide (x.1 ∈ satVerts M) := BagState.cast_sat hsub.1.symm s_b x
    have hsb_m : s_b'.matchedIn x = decide (x.1 ∈ satVerts (M ∩ b.introEdges)) :=
      BagState.cast_matchedIn hsub.1.symm s_b x
    refine ⟨hsp_sat.trans hsa_sat.symm, hsp_sat.trans hsb_sat.symm, ?_, ?_,
      hφ_inj ((hmap_sp_r x).trans (hmap_sa_r x).symm),
      hφ_inj ((hmap_sp_r x).trans (hmap_sb_rank x).symm)⟩
    · rintro ⟨ha_m, hb_m⟩
      rw [hsb_m] at hb_m
      obtain ⟨e₁, he₁, hx₁⟩ := mem_satVerts.1 (of_decide_eq_true ha_m)
      obtain ⟨e₂, he₂, hx₂⟩ := mem_satVerts.1 (of_decide_eq_true hb_m)
      have hne : e₁ ≠ e₂ := fun eq =>
        Finset.disjoint_left.1 hsub.2.2.1 (mem_inter.1 he₁).2 (eq ▸ (mem_inter.1 he₂).2)
      exact hcert.1.2 e₁ (mem_inter.1 he₁).1 e₂ (mem_inter.1 he₂).1 hne x.1 hx₁ hx₂
    · rw [hsb_m]
      change decide (x.1 ∈ satVerts (M ∩ (a.introEdges ∪ b.introEdges))) =
        (decide (x.1 ∈ satVerts (M ∩ a.introEdges)) ||
          decide (x.1 ∈ satVerts (M ∩ b.introEdges)))
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, mem_satVerts, mem_inter, mem_union]
      constructor
      · rintro ⟨e, ⟨heM, hea | heb⟩, hxe⟩
        · exact Or.inl ⟨e, ⟨heM, hea⟩, hxe⟩
        · exact Or.inr ⟨e, ⟨heM, heb⟩, hxe⟩
      · rintro (⟨e, ⟨heM, hea⟩, hxe⟩ | ⟨e, ⟨heM, heb⟩, hxe⟩)
        · exact ⟨e, ⟨heM, Or.inl hea⟩, hxe⟩
        · exact ⟨e, ⟨heM, Or.inr heb⟩, hxe⟩
  · funext x y
    apply hφ_inj
    rw [hmap_sp_in x y, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone, coe_union]
    have hsep : ∀ {p q z : V}, s(p, q) ∈ (↑a.introEdges : Set (Sym2 V)) →
        s(q, z) ∈ (↑b.introEdges : Set (Sym2 V)) → q ∈ a.bag := NiceTD.join_sep hsub
    rw [bottleneckVal_union_eq_mmJoinList hsep x.2 y.2]
    exact mmJoinList_bag_eq_mmJoinBag a.bag _ _ _ _
      (fun p q => (hmap_sa_in p q).symm) (fun p q => (hmap_sb_in p q).symm) x y
  · funext x y
    apply hφ_inj
    rw [hmap_sa_out x y, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
    have hsep : ∀ {p q z : V}, s(p, q) ∈ E_out →
        s(q, z) ∈ (↑b.introEdges : Set (Sym2 V)) → q ∈ a.bag :=
      fun hpq hqz => hctx.boundary _ _ (by rw [Sym2.eq_swap]; exact hpq)
        (mem_union_right _ (NiceTD.endpoints_mem_allVerts hsub.2.2.2.2 hqz).1)
    rw [bottleneckVal_union_eq_mmJoinList hsep x.2 y.2]
    exact mmJoinList_bag_eq_mmJoinBag a.bag _ _ _ _
      (fun p q => (hmap_sp_out p q).symm) (fun p q => (hmap_sb_in p q).symm) x y
  · funext x y
    apply hφ_inj
    rw [hmap_sb_out x y, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
    have hsep : ∀ {p q z : V}, s(p, q) ∈ E_out →
        s(q, z) ∈ (↑a.introEdges : Set (Sym2 V)) → q ∈ a.bag :=
      fun hpq hqz => hctx.boundary _ _ (by rw [Sym2.eq_swap]; exact hpq)
        (mem_union_left _ (NiceTD.endpoints_mem_allVerts hsub.2.2.2.1 hqz).1)
    rw [bottleneckVal_union_eq_mmJoinList hsep x.2 y.2]
    exact mmJoinList_bag_eq_mmJoinBag a.bag _ _ _ _
      (fun p q => (hmap_sp_out p q).symm) (fun p q => (hmap_sa_in p q).symm) x y

/-- Inductive completeness of `dpTable`: for any matching `M` with bottleneck rank certificate
`r`, every valid subtree context `(td, E_out)` partitioning `G.edgeSet` achieves at least
`matchWeight w (M ∩ td.introEdges)` at the canonical projected state `projState G M r td E_out`. -/
theorem dpTable_complete {G : SimpleGraph V} {t : ℕ} (w : Sym2 V → ℕ)
    {M : Finset (Sym2 V)} {r : V → ℚ} (hcert : IsRankCert G M r) :
    ∀ (td : NiceTD V) (E_out : Set (Sym2 V)),
      NiceTD.SubtreeValid G t td →
      NiceTD.CtxValid G td E_out →
      (↑td.introEdges : Set (Sym2 V)) ∪ E_out = G.edgeSet →
      ((matchWeight w (M ∩ td.introEdges) : ℕ) : WithBot ℕ) ≤
        dpTable w td (projState G M r td E_out) := by
  intro td
  induction td with
  | leaf =>
    intro E_out _ _ _
    simp [dpTable, NiceTD.introEdges, matchWeight]
  | introV v c ih =>
    intro E_out hsub hctx hpart
    have hih := ih E_out hsub.2.2 (NiceTD.ctxValid_introV hsub hctx) hpart
    let s_p : BagState (insert v c.bag) := projState G M r (NiceTD.introV v c) E_out
    let s_c : BagState c.bag := projState G M r c E_out
    let hA_sub := activeRats_mono_bag (G := G) (M := M) (r := r) (subset_insert v c.bag)
      (↑c.introEdges) E_out
    let ι : MonoEmb s_c.numLevels s_p.numLevels := ⟨embSub hA_sub, embSub_strictMono hA_sub⟩
    have hstep : IntroVStep v s_p s_c ι.1 := projState_introVStep hsub
    calc ((matchWeight w (M ∩ (NiceTD.introV v c).introEdges) : ℕ) : WithBot ℕ)
        ≤ dpTable w c s_c := hih
      _ = (if IntroVStep v s_p s_c ι.1 then dpTable w c s_c else ⊥) := by simp [hstep]
      _ ≤ Finset.univ.sup (fun ι' : MonoEmb s_c.numLevels s_p.numLevels =>
            if IntroVStep v s_p s_c ι'.1 then dpTable w c s_c else ⊥) :=
          le_sup (f := fun ι' : MonoEmb s_c.numLevels s_p.numLevels =>
            if IntroVStep v s_p s_c ι'.1 then dpTable w c s_c else ⊥) (mem_univ ι)
      _ ≤ dpTable w (NiceTD.introV v c) s_p :=
          le_sup (f := fun s_c' : BagState c.bag =>
            Finset.univ.sup fun ι' : MonoEmb s_c'.numLevels s_p.numLevels =>
              if IntroVStep v s_p s_c' ι'.1 then dpTable w c s_c' else ⊥) (mem_univ s_c)
  | forgetV v c ih =>
    intro E_out hsub hctx hpart
    have hih := ih E_out hsub.2 (NiceTD.ctxValid_forgetV hctx) hpart
    let s_p : BagState (c.bag.erase v) := projState G M r (NiceTD.forgetV v c) E_out
    let s_c : BagState c.bag := projState G M r c E_out
    let hA_sub := activeRats_mono_bag (G := G) (M := M) (r := r) (erase_subset v c.bag)
      (↑c.introEdges) E_out
    let ι : MonoEmb s_p.numLevels s_c.numLevels := ⟨embSub hA_sub, embSub_strictMono hA_sub⟩
    have hstep : ForgetVStep v hsub.1 s_p s_c ι.1 :=
      projState_forgetVStep hcert hsub hctx hpart
    calc ((matchWeight w (M ∩ (NiceTD.forgetV v c).introEdges) : ℕ) : WithBot ℕ)
        ≤ dpTable w c s_c := hih
      _ = (if ForgetVStep v hsub.1 s_p s_c ι.1 then dpTable w c s_c else ⊥) := by simp [hstep]
      _ ≤ Finset.univ.sup (fun ι' : MonoEmb s_p.numLevels s_c.numLevels =>
            if ForgetVStep v hsub.1 s_p s_c ι'.1 then dpTable w c s_c else ⊥) :=
          le_sup (f := fun ι' : MonoEmb s_p.numLevels s_c.numLevels =>
            if ForgetVStep v hsub.1 s_p s_c ι'.1 then dpTable w c s_c else ⊥) (mem_univ ι)
      _ ≤ dpTable w (NiceTD.forgetV v c) s_p := by
          simp only [dpTable, hsub.1, ↓reduceDIte]
          exact le_sup (f := fun s_c' : BagState c.bag =>
            Finset.univ.sup fun ι' : MonoEmb s_p.numLevels s_c'.numLevels =>
              if ForgetVStep v hsub.1 s_p s_c' ι'.1 then dpTable w c s_c' else ⊥) (mem_univ s_c)
  | introE u v c ih =>
    intro E_out hsub hctx hpart
    have hpart_c : (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u, v) E_out = G.edgeSet := by
      rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
    have hih := ih (insert s(u, v) E_out) hsub.2.2.2.2 (NiceTD.ctxValid_introE hsub hctx) hpart_c
    let s_p : BagState c.bag := projState G M r (NiceTD.introE u v c) E_out
    let s_c : BagState c.bag := projState G M r c (insert s(u, v) E_out)
    let jo : JointOrder2 s_p.numLevels s_c.numLevels := jointOrder2OfFinsets
      (activeRats G M r c.bag (↑(insert s(u, v) c.introEdges)) E_out)
      (activeRats G M r c.bag (↑c.introEdges) (insert s(u, v) E_out))
    let uB : c.bag := ⟨u, hsub.2.1⟩
    let vB : c.bag := ⟨v, hsub.2.2.1⟩
    have hstep0 := projState_introEStep hcert hsub hctx hpart
    by_cases huvM : s(u, v) ∈ M
    · have hstep : IntroEStep uB vB true s_p s_c jo := by
        simpa only [decide_eq_true huvM] using hstep0
      have hM_eq : M ∩ (NiceTD.introE u v c).introEdges = insert s(u, v) (M ∩ c.introEdges) := by
        ext e; simp only [NiceTD.introEdges, mem_inter, mem_insert]; constructor
        · rintro ⟨heM, rfl | hec⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨heM, hec⟩
        · rintro (rfl | ⟨heM, hec⟩)
          · exact ⟨huvM, Or.inl rfl⟩
          · exact ⟨heM, Or.inr hec⟩
      have hnot_in_c : s(u, v) ∉ M ∩ c.introEdges := fun h => hsub.2.2.2.1 (mem_inter.1 h).2
      have hweight : matchWeight w (M ∩ (NiceTD.introE u v c).introEdges) =
          matchWeight w (M ∩ c.introEdges) + w s(u, v) := by
        rw [hM_eq]; simp [matchWeight, sum_insert hnot_in_c, add_comm]
      calc ((matchWeight w (M ∩ (NiceTD.introE u v c).introEdges) : ℕ) : WithBot ℕ)
          = addWeight (w s(u, v)) (matchWeight w (M ∩ c.introEdges) : ℕ) := by
            rw [hweight]; rfl
        _ ≤ addWeight (w s(u, v)) (dpTable w c s_c) := addWeight_mono hih
        _ = (if IntroEStep uB vB true s_p s_c jo then
              addWeight (w s(u, v)) (dpTable w c s_c) else ⊥) := by simp [hstep]
        _ ≤ max (if IntroEStep uB vB false s_p s_c jo then dpTable w c s_c else ⊥)
              (if IntroEStep uB vB true s_p s_c jo then
                addWeight (w s(u, v)) (dpTable w c s_c) else ⊥) := le_max_right _ _
        _ ≤ Finset.univ.sup (fun jo' : JointOrder2 s_p.numLevels s_c.numLevels =>
              max (if IntroEStep uB vB false s_p s_c jo' then dpTable w c s_c else ⊥)
                (if IntroEStep uB vB true s_p s_c jo' then
                  addWeight (w s(u, v)) (dpTable w c s_c) else ⊥)) :=
            le_sup (f := fun jo' : JointOrder2 s_p.numLevels s_c.numLevels =>
              max (if IntroEStep uB vB false s_p s_c jo' then dpTable w c s_c else ⊥)
                (if IntroEStep uB vB true s_p s_c jo' then
                  addWeight (w s(u, v)) (dpTable w c s_c) else ⊥)) (mem_univ jo)
        _ ≤ dpTable w (NiceTD.introE u v c) s_p := by
            simp only [dpTable, hsub.2.1, hsub.2.2.1, ↓reduceDIte]
            exact le_sup (f := fun s_c' : BagState c.bag =>
              Finset.univ.sup fun jo' : JointOrder2 s_p.numLevels s_c'.numLevels =>
                max (if IntroEStep uB vB false s_p s_c' jo' then dpTable w c s_c' else ⊥)
                  (if IntroEStep uB vB true s_p s_c' jo' then
                    addWeight (w s(u, v)) (dpTable w c s_c') else ⊥)) (mem_univ s_c)
    · have hstep : IntroEStep uB vB false s_p s_c jo := by
        simpa only [decide_eq_false huvM] using hstep0
      have hM_eq : M ∩ (NiceTD.introE u v c).introEdges = M ∩ c.introEdges := by
        ext e; simp only [NiceTD.introEdges, mem_inter, mem_insert]
        constructor
        · rintro ⟨heM, rfl | hec⟩
          · exact False.elim (huvM heM)
          · exact ⟨heM, hec⟩
        · rintro ⟨heM, hec⟩
          exact ⟨heM, Or.inr hec⟩
      calc ((matchWeight w (M ∩ (NiceTD.introE u v c).introEdges) : ℕ) : WithBot ℕ)
          = ((matchWeight w (M ∩ c.introEdges) : ℕ) : WithBot ℕ) := by rw [hM_eq]
        _ ≤ dpTable w c s_c := hih
        _ = (if IntroEStep uB vB false s_p s_c jo then dpTable w c s_c else ⊥) := by simp [hstep]
        _ ≤ max (if IntroEStep uB vB false s_p s_c jo then dpTable w c s_c else ⊥)
              (if IntroEStep uB vB true s_p s_c jo then
                addWeight (w s(u, v)) (dpTable w c s_c) else ⊥) := le_max_left _ _
        _ ≤ Finset.univ.sup (fun jo' : JointOrder2 s_p.numLevels s_c.numLevels =>
              max (if IntroEStep uB vB false s_p s_c jo' then dpTable w c s_c else ⊥)
                (if IntroEStep uB vB true s_p s_c jo' then
                  addWeight (w s(u, v)) (dpTable w c s_c) else ⊥)) :=
            le_sup (f := fun jo' : JointOrder2 s_p.numLevels s_c.numLevels =>
              max (if IntroEStep uB vB false s_p s_c jo' then dpTable w c s_c else ⊥)
                (if IntroEStep uB vB true s_p s_c jo' then
                  addWeight (w s(u, v)) (dpTable w c s_c) else ⊥)) (mem_univ jo)
        _ ≤ dpTable w (NiceTD.introE u v c) s_p := by
            simp only [dpTable, hsub.2.1, hsub.2.2.1, ↓reduceDIte]
            exact le_sup (f := fun s_c' : BagState c.bag =>
              Finset.univ.sup fun jo' : JointOrder2 s_p.numLevels s_c'.numLevels =>
                max (if IntroEStep uB vB false s_p s_c' jo' then dpTable w c s_c' else ⊥)
                  (if IntroEStep uB vB true s_p s_c' jo' then
                    addWeight (w s(u, v)) (dpTable w c s_c') else ⊥)) (mem_univ s_c)
  | join a b iha ihb =>
    intro E_out hsub hctx hpart
    have hpart_a : (↑a.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑b.introEdges) = G.edgeSet := by
      rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
    have hpart_b : (↑b.introEdges : Set (Sym2 V)) ∪ (E_out ∪ ↑a.introEdges) = G.edgeSet := by
      rw [← hpart]; ext e; simp [NiceTD.introEdges]; tauto
    have hiha := iha (E_out ∪ ↑b.introEdges) hsub.2.2.2.1 (NiceTD.ctxValid_join_left hsub hctx)
      hpart_a
    have hihb := ihb (E_out ∪ ↑a.introEdges) hsub.2.2.2.2 (NiceTD.ctxValid_join_right hsub hctx)
      hpart_b
    let s_p : BagState a.bag := projState G M r (NiceTD.join a b) E_out
    let s_a : BagState a.bag := projState G M r a (E_out ∪ ↑b.introEdges)
    let s_b : BagState b.bag := projState G M r b (E_out ∪ ↑a.introEdges)
    let s_b' : BagState a.bag := s_b.cast hsub.1.symm
    let jo : JointOrder3 s_p.numLevels s_a.numLevels s_b'.numLevels :=
      projJoinOrder3 G M r a b E_out hsub.1
    have hstep : JoinStep s_p s_a s_b' jo := projState_joinStep hcert hsub hctx
    have hdisj_M : Disjoint (M ∩ a.introEdges) (M ∩ b.introEdges) :=
      hsub.2.2.1.mono inter_subset_right inter_subset_right
    have hM_union : M ∩ (NiceTD.join a b).introEdges = (M ∩ a.introEdges) ∪ (M ∩ b.introEdges) := by
      ext e; simp only [NiceTD.introEdges, mem_inter, mem_union]; tauto
    have hweight : matchWeight w (M ∩ (NiceTD.join a b).introEdges) =
        matchWeight w (M ∩ a.introEdges) + matchWeight w (M ∩ b.introEdges) := by
      rw [hM_union]; simp [matchWeight, sum_union hdisj_M]
    calc ((matchWeight w (M ∩ (NiceTD.join a b).introEdges) : ℕ) : WithBot ℕ)
        = addWB (matchWeight w (M ∩ a.introEdges) : ℕ) (matchWeight w (M ∩ b.introEdges) : ℕ) := by
          rw [hweight]; rfl
      _ ≤ addWB (dpTable w a s_a) (dpTable w b s_b) := addWB_mono hiha hihb
      _ = (if JoinStep s_p s_a s_b' jo then addWB (dpTable w a s_a) (dpTable w b s_b) else ⊥) := by
          simp [hstep]
      _ ≤ Finset.univ.sup (fun jo' : JointOrder3 s_p.numLevels s_a.numLevels s_b'.numLevels =>
            if JoinStep s_p s_a s_b' jo' then addWB (dpTable w a s_a) (dpTable w b s_b) else ⊥) :=
          le_sup (f := fun jo' : JointOrder3 s_p.numLevels s_a.numLevels s_b'.numLevels =>
            if JoinStep s_p s_a s_b' jo' then addWB (dpTable w a s_a) (dpTable w b s_b) else ⊥)
            (mem_univ jo)
      _ ≤ Finset.univ.sup (fun s_b1 : BagState b.bag =>
            Finset.univ.sup fun jo' :
                JointOrder3 s_p.numLevels s_a.numLevels (s_b1.cast hsub.1.symm).numLevels =>
              if JoinStep s_p s_a (s_b1.cast hsub.1.symm) jo' then
                addWB (dpTable w a s_a) (dpTable w b s_b1) else ⊥) :=
          le_sup (f := fun s_b1 : BagState b.bag =>
            Finset.univ.sup fun jo' :
                JointOrder3 s_p.numLevels s_a.numLevels (s_b1.cast hsub.1.symm).numLevels =>
              if JoinStep s_p s_a (s_b1.cast hsub.1.symm) jo' then
                addWB (dpTable w a s_a) (dpTable w b s_b1) else ⊥) (mem_univ s_b)
      _ ≤ dpTable w (NiceTD.join a b) s_p := by
          simp only [dpTable, hsub.1, ↓reduceDIte]
          exact le_sup (f := fun s_a1 : BagState a.bag =>
            Finset.univ.sup fun s_b1 : BagState b.bag =>
              Finset.univ.sup fun jo' :
                  JointOrder3 s_p.numLevels s_a1.numLevels (s_b1.cast hsub.1.symm).numLevels =>
                if JoinStep s_p s_a1 (s_b1.cast hsub.1.symm) jo' then
                  addWB (dpTable w a s_a1) (dpTable w b s_b1) else ⊥) (mem_univ s_a)

/-- **Optimizer Completeness**: for any valid nice tree decomposition `td` of `G`,
`maxWeightURM G w ≤ urmOptimizer w td`. -/
theorem maxWeightURM_le_urmOptimizer {G : SimpleGraph V} {t : ℕ} (w : Sym2 V → ℕ)
    {td : NiceTD V} (hroot : NiceTD.RootValid G t td) :
    maxWeightURM G w ≤ urmOptimizer w td := by
  obtain ⟨M, hurm, hMw⟩ := exists_urm_eq_maxWeightURM G w
  obtain ⟨r, _, hcert⟩ := exists_rankCert_of_isUniquelyRestricted hurm
  have hpart : (↑td.introEdges : Set (Sym2 V)) ∪ ∅ = G.edgeSet := by
    rw [Set.union_empty]; exact hroot.2.2
  have hcomp := dpTable_complete w hcert td ∅ hroot.1 (NiceTD.ctxValid_root hroot) hpart
  have hM_eq : M ∩ td.introEdges = M := by
    ext e
    simp only [mem_inter, and_iff_left_iff_imp]
    intro he
    have : e ∈ G.edgeSet := hurm.1.1 e he
    rw [← hroot.2.2] at this
    exact this
  rw [hM_eq, hMw] at hcomp
  have hs_eq : projState G M r td ∅ = BagState.empty.cast hroot.2.1.symm := by
    have hcast : ∀ {B : Finset V} (h : B = ∅) (s : BagState B), s = BagState.empty.cast h.symm := by
      intro B h s; subst h; exact BagState.eq_empty s
    exact hcast hroot.2.1 _
  rw [hs_eq] at hcomp
  unfold urmOptimizer
  simp only [hroot.2.1, ↓reduceDIte]
  cases hdp : dpTable w td (BagState.empty.cast hroot.2.1.symm) with
  | bot =>
    rw [hdp] at hcomp
    exact False.elim (not_le_of_gt (WithBot.bot_lt_coe _) hcomp)
  | coe k =>
    rw [hdp] at hcomp
    exact WithBot.coe_le_coe.1 hcomp

/-- **Main Exactness Theorem (Weighted URM)**: for any finite simple graph `G`, edge weights
`w : Sym2 V → ℕ`, and valid width-`t` nice tree decomposition `td`, the deterministic DP
`urmOptimizer w td` computes `maxWeightURM G w` exactly. -/
theorem urmOptimizer_eq_maxWeightURM {G : SimpleGraph V} {t : ℕ} (w : Sym2 V → ℕ)
    {td : NiceTD V} (hroot : NiceTD.RootValid G t td) :
    urmOptimizer w td = maxWeightURM G w :=
  le_antisymm (urmOptimizer_le_maxWeightURM w hroot) (maxWeightURM_le_urmOptimizer w hroot)

/-- **Main Exactness Theorem (Unweighted URM)**: `urmOptimizer (fun _ => 1) td` computes the
maximum cardinality `maxCardURM G` of a uniquely restricted matching of `G` exactly. -/
theorem urmOptimizer_eq_maxCardURM {G : SimpleGraph V} {t : ℕ}
    {td : NiceTD V} (hroot : NiceTD.RootValid G t td) :
    urmOptimizer (fun _ => 1) td = maxCardURM G :=
  urmOptimizer_eq_maxWeightURM (fun _ => 1) hroot

end Completeness

end URMTreewidth
