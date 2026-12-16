import MathProofs.PooledExposure.Model

/-!
# A one-cell inequality without conditional entropies

Fix one desired view. Replace one secret in turn by all possible values.
With the last share held fixed, the possible extensions to an auxiliary
private view are disjoint by recovery. This costs a factor of the alphabet
size at each step, even for a nonuniform dealer and arbitrary share types.
-/

noncomputable section
namespace PooledExposure

open Finset
open scoped Classical

variable {J F V R : Type} [Fintype F] [Fintype R]
  {p : Plan J} {μ : Law R} {d : (J → F) → R → Shares p V} {B : ℕ}

lemma Law.prob_mono (μ : Law R) {E G : R → Prop} (h : ∀ r, E r → G r) :
    μ.prob E ≤ μ.prob G := by
  apply sum_le_sum
  intro r _
  by_cases he : E r
  · simp [he, h r he]
  · by_cases hg : G r <;> simp [he, hg, μ.nonneg]

lemma Law.packing (μ : Law R) (f : F → R → Prop) (g : R → Prop)
    (sub : ∀ a r, f a r → g r) (uniq : ∀ a b r, f a r → f b r → a = b) :
    ∑ a, μ.prob (f a) ≤ μ.prob g := by
  unfold Law.prob
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  by_cases h : ∃ a, f a r
  · obtain ⟨a, ha⟩ := h
    rw [sum_eq_single a]
    · simp [ha, sub a r ha]
    · intro b _ hb
      exact ite_eq_right fun hf => hb (uniq b a r hf ha)
    · simp
  · push Not at h
    simp only [ite_eq_right (h _), sum_const_zero]
    split <;> simp [μ.nonneg]

def put (A : Roster p) (j : J) (U : Finset (Fin (p.n j))) : Roster p :=
  Function.update A j U

@[simp] lemma put_here (A : Roster p) (j : J) (U : Finset (Fin (p.n j))) :
    put A j U j = U := Function.update_self ..

lemma put_away (A : Roster p) {j l : J} (U : Finset (Fin (p.n j))) (h : l ≠ j) :
    put A j U l = A l := Function.update_of_ne h ..

lemma agree_iff (A : Roster p) (j : J) (U : Finset (Fin (p.n j)))
    (hA : A j = ∅) (x y : Shares p V) :
    Agree p (put A j U) x y ↔ Agree p A x y ∧ ∀ i ∈ U, x j i = y j i := by
  constructor
  · intro h
    refine ⟨fun l i hi => h l i ?_, fun i hi => h j i (by simpa)⟩
    by_cases hl : l = j
    · subst l
      simp [hA] at hi
    · rwa [put_away A U hl]
  · rintro ⟨h, hj⟩ l i hi
    by_cases hl : l = j
    · subst l
      exact hj i (by simpa using hi)
    · exact h l i (by rwa [put_away A U hl] at hi)

lemma reads_agree (A : Roster p) (y : Shares p V) :
    Reads p A (fun x => Agree p A x y) := by
  intro x z h
  exact ⟨fun hx j i hi => (h j i hi).symm.trans (hx j i hi),
    fun hz j i hi => (h j i hi).trans (hz j i hi)⟩

def mass (μ : Law R) (d : (J → F) → R → Shares p V)
    (s : J → F) (y : Shares p V) (A : Roster p) : ℝ :=
  μ.prob fun r => Agree p A (d s r) y

variable [Fintype J]

theorem one_cell (recov : Recovers p d) (priv : Private p B μ d)
    (s : J → F) (y : Shares p V) (A : Roster p) (j : J) (hA : A j = ∅)
    (safe : ∀ U, U.card ≤ p.k j → Protected p B (put A j U))
    (U : Finset (Fin (p.n j))) (i : Fin (p.n j)) (hi : i ∉ U) (hu : U.card < p.k j) :
    (Fintype.card F : ℝ) * mass μ d s y (put A j (insert i U)) ≤
      mass μ d s y (put A j U) := by
  obtain ⟨T, hUT, ht, hk⟩ := exists_subsuperset_card_eq
    (show U ⊆ univ.erase i from fun a ha => mem_erase.mpr
      ⟨by rintro rfl; contradiction, mem_univ a⟩) hu.le
    (show p.k j ≤ (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have := p.room j
      omega)
  have hiT : i ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
  let alt := fun a : F => Function.update s j a
  let E := fun a (x : Shares p V) =>
    Agree p (put A j U) x y ∧
    ∃ r, d (alt a) r j i = y j i ∧ ∀ l ∈ T, d (alt a) r j l = x j l
  have test (a : F) : Reads p (put A j T) (E a) := by
    intro x z hx
    have h := (agree_iff A j T hA x z).mp hx
    have he := reads_agree (put A j U) y x z
      ((agree_iff A j U hA x z).mpr ⟨h.1, fun l hl => h.2 l (hUT hl)⟩)
    exact ⟨fun ⟨hy,r,hr,hr'⟩ => ⟨he.mp hy,r,hr,fun l hl => (hr' l hl).trans (h.2 l hl)⟩,
      fun ⟨hy,r,hr,hr'⟩ => ⟨he.mpr hy,r,hr,fun l hl => (hr' l hl).trans (h.2 l hl).symm⟩⟩
  have step (a : F) : mass μ d s y (put A j (insert i U)) ≤
      μ.prob (fun r => E a (d s r)) := by
    unfold mass
    rw [priv _ (safe _ (by rw [card_insert_of_notMem hi]; omega)) s (alt a) _
      (reads_agree _ y), priv _ (safe T hk.le) s (alt a) _ (test a)]
    apply Law.prob_mono
    intro r hr
    obtain ⟨ha, hb⟩ := (agree_iff A j _ hA _ _).mp hr
    exact ⟨(agree_iff A j U hA _ _).mpr ⟨ha, fun l hl => hb l (mem_insert_of_mem hl)⟩,
      r, hb i (mem_insert_self ..), fun _ _ => rfl⟩
  calc
    _ = ∑ _ : F, mass μ d s y (put A j (insert i U)) := by simp
    _ ≤ ∑ a : F, μ.prob (fun r => E a (d s r)) := sum_le_sum fun a _ => step a
    _ ≤ _ := by
      apply Law.packing μ (fun a r => E a (d s r)) _ (fun _ _ h => h.1)
      rintro a b r ⟨_,u,hu',hU⟩ ⟨_,v,hv',hV⟩
      have h := recov (alt a) (alt b) u v j (insert i T)
        (by rw [card_insert_of_notMem hiT, hk]; omega) (by
          intro l hl
          rcases mem_insert.mp hl with rfl | hl
          · exact hu'.trans hv'.symm
          · exact (hU l hl).trans (hV l hl).symm)
      simpa [alt] using h

end PooledExposure
