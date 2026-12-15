import MathProofs.PooledExposure.Scheme

/-!
# Capped rosters and square projections
-/

noncomputable section
namespace PooledExposure
open Finset Matrix
open scoped Classical

variable {J E F : Type} [Fintype J] [Field E] [Field F] [Algebra E F]
  {p : Plan J} {B : ℕ}

/-- Add cells under their individual caps until the requested size is reached. -/
theorem extend {A : Roster p} (ha : Capped p A) (m : ℕ)
    (hm : size p A ≤ m) (hu : m ≤ ∑ j, p.k j) :
    ∃ T : Roster p, A ≤ T ∧ Capped p T ∧ size p T = m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨A, le_rfl, ha, rfl⟩
  | succ m _ ih =>
    obtain ⟨T, hat, cap, hs⟩ := ih (by omega)
    obtain ⟨j, -, hj⟩ := exists_lt_of_sum_lt (show size p T < ∑ j, p.k j by omega)
    have ht : (T j).card < (univ : Finset (Fin (p.n j))).card := by
      simpa using hj.trans (p.room j)
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card ht
    let U : Roster p := Function.update T j (insert i (T j))
    have huj : U j = insert i (T j) := Function.update_self ..
    have hul (l : J) (h : l ≠ j) : U l = T l := Function.update_of_ne h ..
    refine ⟨U, hat.trans ?_, ?_, ?_⟩
    · intro l
      by_cases hl : l = j
      · subst l
        rw [huj]
        exact subset_insert ..
      · exact (hul l hl).ge
    · intro l
      by_cases hl : l = j
      · subst l
        rw [huj, card_insert_of_notMem hi]
        exact hj
      · rw [hul l hl]
        exact cap l
    · have he (l : J) : (U l).card = (T l).card + if l = j then 1 else 0 := by
        by_cases hl : l = j
        · subst l
          simp [huj, hi]
        · simp [hul l hl, hl]
      simp only [size, he, sum_add_distrib]
      unfold size at hs
      simp [hs]

def counts (A : Roster p) : J → ℕ := fun j => (A j).card

def index (A : Roster p) (j : J) : Fin (counts A j) ≃ ↥(A j) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (A j))).symm

def view (A : Roster p) (y : Shares p F) : Row (counts A) → F :=
  fun i => y i.1 (index A i.1 i.2).val

omit [Fintype J] [Field F] in
lemma view_eq_iff (A : Roster p) (x y : Shares p F) :
    view A x = view A y ↔ Agree p A x y := by
  constructor
  · intro h j i hi
    have he := congrFun h ⟨j,(index A j).symm ⟨i,hi⟩⟩
    simpa only [view, Equiv.apply_symm_apply] using he
  · intro h
    exact funext fun i => h i.1 _ (index A i.1 i.2).property

namespace Parameters
variable (c : Parameters p B E F)

/-- Every full capped roster gives a bijection for each fixed secret vector. -/
theorem square [Fintype F] (A : Roster p) (ha : Capped p A) (hs : size p A = words p B)
    (s : J → F) : Function.Bijective (fun v => view A (c.deal s v)) := by
  have hc : Fintype.card (Row (counts A)) = words p B := by
    unfold Row
    rw [Fintype.card_sigma]
    refine Eq.trans ?_ hs
    exact sum_congr rfl fun j _ => Fintype.card_fin (counts A j)
  let τ := Fintype.equivFinOfCardEq hc
  let z : Row (counts A) → E := view A c.α
  have hz (j : J) : Function.Injective (fun i => z ⟨j,i⟩) :=
    (c.localDistinct j).comp (Subtype.val_injective.comp (index A j).injective)
  have hn (i) : z i ≠ 0 := c.nonzero _ _
  let M := (system τ c.β z).scaled p.k (algebraMap E F) c.x
  have hM : M.det ≠ 0 := full_rank τ _ _ c.distinct hz hn ha c.x c.x_ne
    (c.degree (counts A) ha hs)
  have hm : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hM.isUnit)
  have hm' (v : Seed p B F) (i : Row (counts A)) :
      view A (c.deal s v) i = s i.1 + (M *ᵥ (v ∘ τ)) i := by
    unfold M Rows.scaled
    rw [action]
    exact c.formula _ _ _ _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro v w h
    have he : v ∘ τ = w ∘ τ := by
      apply hm
      funext i
      apply add_left_cancel (a := s i.1)
      rw [← hm', ← hm']
      exact congrFun h i
    funext i
    simpa using congrFun he (τ.symm i)
  · simp [Seed, hc]

end Parameters
end PooledExposure
