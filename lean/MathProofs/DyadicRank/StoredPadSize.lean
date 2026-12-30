import MathProofs.DyadicRank.StoredPadRows

/-! Padding increases the number of sites, but the largest input
formula is no larger than the bound for the merged rows. -/
noncomputable section
namespace DyadicRank.StoredPad
open Tape (Formula)
open Tape.Ram (SimpleFormula)
open StoredJet (Site)
variable {n p h : ℕ} {I : Type}

def Small (h : ℕ) (z : Formula I) : Prop := SimpleFormula z ∧ z.size ≤ h

theorem small_zero (hh : 1 ≤ h) : Small (I := I) h (.lit 0) := ⟨Or.inl rfl,hh⟩

theorem extend_small (hh : 1 ≤ h) {z : Fin n → Formula I} (hz : ∀ x, Small h (z x))
    (t : Fin (n+n)) : Small h (extend z t) := by
  rcases cases_vertex t with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rw [extend_old]
    exact hz x
  · rw [extend_extra]
    exact small_zero hh

theorem middle_small (a : Fin n) (hh : 1 ≤ h) (j : ℕ) (zs : List (Fin n → Formula I))
    (hz : ∀ z ∈ zs, ∀ x, Small h (z x)) (i : Fin j) (t : Fin (n+n)) :
    Small h (middle a j zs i t) := by
  induction j generalizing zs with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    cases zs with
    | nil =>
      simp only [middle,marker]
      split
      · exact ⟨Or.inr (Or.inl rfl),hh⟩
      · exact small_zero hh
    | cons z zs =>
      cases i using Fin.cases with
      | zero =>
        rw [middle,Fin.cons_zero]
        exact extend_small hh (hz z List.mem_cons_self) t
      | succ i =>
        rw [middle,Fin.cons_succ]
        exact ih zs (fun u hu => hz u (List.mem_cons_of_mem _ hu)) i

theorem inputs_small (a : Fin n) (hh : 2 ≤ h) (zs : List (Fin n → Formula (Site n p)))
    (hz : ∀ z ∈ zs, ∀ x, Small h (z x)) (i : Site (n+n) p) : Small h (inputs a zs i) := by
  obtain ⟨b,t⟩ := i
  cases b with
  | inl b =>
    rw [inputs]
    exact extend_small (I := Site n p) (z := fun y => .leaf (.inl b,y))
      (by omega) (fun _ => ⟨True.intro,hh⟩) t
  | inr i => exact middle_small a (by omega) p zs hz i t

end DyadicRank.StoredPad
