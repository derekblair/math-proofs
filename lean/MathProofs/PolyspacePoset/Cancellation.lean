import MathProofs.PolyspacePoset.Relabel

/-! Orbit sums for each two-label component. The multiplier can
include all the remaining units, as long as their labels are disjoint. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] {P H S : Finset α} {a b : α}

def Unchanged (S : Finset α) (F : List α → ℚ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ v, F (exchangeAt a b v) = F v

theorem unaffected (d : Disjoint H S) (ha : a ∈ S) (hb : b ∈ S) (v : List α) :
    ∀ x ∈ H, (exchangeAt a b v).idxOf x = v.idxOf x := by
  intro x hx
  have u := disjoint_left.mp d hx
  have l : x ≠ a := by rintro rfl; contradiction
  have r : x ≠ b := by rintro rfl; contradiction
  simp [label_index,Equiv.swap_apply_def,l,r]

variable [PartialOrder α] [DecidableLT α]

theorem swap_identity {v : List α} (core : respects v H) (lt : a < b)
    (ha : a ∈ P) (hv : v ∈ arrangements P) (d : Disjoint H ({a,b} : Finset α)) :
    contribution H v (.pair a b) + contribution H (exchangeAt a b v) (.pair a b) =
      2 * (flag (acceptsUnit v H (.pair a b)) +
        flag (acceptsUnit (exchangeAt a b v) H (.pair a b))) := by
  have h := unaffected d (a := a) (b := b) (by simp) (by simp) v
  have e : (exchangeAt a b v).idxOf a = v.idxOf b := by simp [label_index]
  have f : (exchangeAt a b v).idxOf b = v.idxOf a := by simp [label_index]
  rw [raw_pair,raw_pair,score_congr h e f]
  simp only [acceptsUnit,between_congr h e,between_congr h f,e,f,flag_and]
  have ma : a ∈ v := List.mem_toFinset.mp ((mem_arrangements.mp hv).2.symm ▸ ha)
  rcases lt_or_gt_of_ne (mt (List.idxOf_inj ma).mp lt.ne) with k|k
  · rw [flag_yes k,flag_no k.not_gt,sym_score core lt k]
    ring
  · rw [flag_no k.not_gt,flag_yes k,add_comm,sym_score core lt k]
    ring

theorem replace_one (F : List α → ℚ) (zero : ∀ v, ¬respects v H → F v = 0)
    (c : Component α) (ok : SoundUnit c) (sub : (members c).toFinset ⊆ P)
    (d : Disjoint H (members c).toFinset) (fixed : Unchanged (members c).toFinset F) :
    (∑ v ∈ arrangements P, F v * contribution H v c) =
      ∑ v ∈ arrangements P, F v * (2 * flag (acceptsUnit v H c)) := by
  cases c with
  | single a =>
    refine sum_congr rfl fun v _ => ?_
    by_cases h : respects v H
    · rw [singleton_score h]; rfl
    rw [zero v h,zero_mul,zero_mul]
  | pair a b =>
    have ha : a ∈ (members (.pair a b)).toFinset := by simp [members]
    have hb : b ∈ (members (.pair a b)).toFinset := by simp [members]
    let f := fun v => F v * contribution H v (.pair a b)
    let g := fun v => F v * (2 * flag (acceptsUnit v H (.pair a b)))
    have eq : (∑ v ∈ arrangements P, (f v + f (exchangeAt a b v))) =
        ∑ v ∈ arrangements P, (g v + g (exchangeAt a b v)) := by
      refine sum_congr rfl fun v hv => ?_
      unfold f g
      rw [fixed _ ha _ hb,← mul_add,← mul_add,← mul_add]
      by_cases h : respects v H
      · rw [swap_identity h (a := a) (b := b) ok (sub ha) hv (by simpa [members] using d)]
      rw [zero _ h,zero_mul,zero_mul]
    rw [sum_add_distrib,sum_add_distrib,swap_sum (sub ha) (sub hb) f,
      swap_sum (sub ha) (sub hb) g] at eq
    change (∑ v ∈ arrangements P, f v) = ∑ v ∈ arrangements P, g v
    linarith

end PolyspacePoset.Volume
