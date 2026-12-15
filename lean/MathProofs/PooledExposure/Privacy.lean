import MathProofs.PooledExposure.Square

/-!
# Exact privacy, including rosters with qualified contexts

Retain at most k cells from each context and pad to a square roster.
Both secret vectors induce bijections on that square. Coupling along
these bijections also fixes all omitted cells in every qualified group.
-/

noncomputable section
namespace PooledExposure
open Finset
open scoped Classical

variable {J E F : Type} [Fintype J] [Field E] [Field F] [Algebra E F]
  {p : Plan J} {B : ℕ}

def Retains (A U : Roster p) : Prop :=
  U ≤ A ∧ ∀ j, (U j).card = min (A j).card (p.k j)

omit [Fintype J] in
lemma retain (A : Roster p) : ∃ U, Retains A U := by
  choose U hs hc using fun j =>
    exists_subset_card_eq (s := A j) (min_le_left (A j).card (p.k j))
  exact ⟨U, hs, hc⟩

lemma Retains.size_eq {A U : Roster p} (h : Retains A U) :
    size p U = charge p A := sum_congr rfl fun j _ => h.2 j

omit [Fintype J] in
lemma Retains.capped {A U : Roster p} (h : Retains A U) :
    Capped p U := fun j => (h.2 j).le.trans (min_le_right ..)

lemma uniform_transport {R : Type} [Fintype R] [Nonempty R] (e : R ≃ R)
    {f g : R → Prop} (h : ∀ r, f r ↔ g (e r)) :
    (uniform R).prob f = (uniform R).prob g := by
  unfold Law.prob
  exact Fintype.sum_equiv e _ _ fun r => by simp [h r, uniform]

namespace Parameters

variable (c : Parameters p B E F) [Fintype F]

def squareEquiv (T : Roster p) (ht : Capped p T) (hs : size p T = words p B) (s : J → F) :
    Seed p B F ≃ (Row (counts T) → F) :=
  Equiv.ofBijective _ (c.square T ht hs s)

/-- Conjugate a prescribed shift on a capped roster by square projections. -/
theorem couple (U : Roster p) (hu : Capped p U) (hs : size p U ≤ words p B)
    (s t : J → F) (δ : Shares p F) :
    ∃ σ : Seed p B F ≃ Seed p B F, ∀ v, Agree p U (c.deal t (σ v)) (c.deal s v + δ) := by
  obtain ⟨T, hUT, cap, sz⟩ := extend hu (words p B) hs (min_le_left ..)
  let a := c.squareEquiv T cap sz s
  let b := c.squareEquiv T cap sz t
  let σ := a.trans ((Equiv.addRight (view T δ)).trans b.symm)
  refine ⟨σ, fun v => ?_⟩
  have h : Agree p T (c.deal t (σ v)) (c.deal s v + δ) := by
    rw [← view_eq_iff]
    change b (b.symm (a v + view T δ)) = a v + view T δ
    exact b.apply_symm_apply _
  exact fun j i hi => h j i (hUT j hi)

theorem mixed : Mixed p B (uniform (Seed p B F)) c.deal := by
  intro A ha s t hst f hf
  obtain ⟨U, hU⟩ := retain A
  obtain ⟨σ, hσ⟩ := c.couple U hU.capped (hU.size_eq.trans_le ha) s t 0
  apply uniform_transport σ
  intro v
  have h := hσ v
  rw [add_zero] at h
  apply hf
  intro j i hi
  by_cases hj : p.k j < (A j).card
  · have hl : p.k j ≤ (U j).card := by rw [hU.2, min_eq_right hj.le]
    exact congrFun (c.determined t s (σ v) v j (U j) (hst _ hj).symm hl (h j)) i |>.symm
  · have he : U j = A j := eq_of_subset_of_card_le (hU.1 j)
      (by rw [hU.2, min_eq_left (le_of_not_gt hj)])
    exact (h j i (he.symm ▸ hi)).symm

end Parameters
end PooledExposure
