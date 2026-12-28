import MathProofs.DyadicRank.MomentLevelAtlas

/-! An occurrence surviving a filter cannot survive any other
level, regardless of repetitions in a list. Loops never survive. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset
open Route (Input)
variable {n : ℕ} {vs : List (Fin n)} {x y : Fin n}

theorem different (h : vs.Nodup) (hx : x ∈ vs.toFinset) {j k : ℕ} (hj : j < k) :
    Disjoint (opposite j vs x) (opposite k vs x) := by
  induction j generalizing k vs with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      have hd := (shores h).2.2
      by_cases he : x ∈ (left vs).toFinset
      · rw [opposite,opposite,ite_eq_left he,ite_eq_left he]
        exact disjoint_left.mpr fun _ ha hb =>
          disjoint_left.mp hd (opposite_subset _ _ _ hb) ha
      · rw [opposite,opposite,ite_eq_right he,ite_eq_right he]
        exact disjoint_left.mpr fun _ ha hb =>
          disjoint_left.mp hd ha (opposite_subset _ _ _ hb)
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hl,hr,_⟩ := shores h
      rcases half_cases h hx with ⟨ha,_⟩|⟨ha,hb⟩
      · simp only [opposite,ite_eq_left ha]
        exact ih hl ha (Nat.lt_of_succ_lt_succ hj)
      · simp only [opposite,ite_eq_right ha]
        exact ih hr hb (Nat.lt_of_succ_lt_succ hj)

def keeps (o : Order (Fin n)) (x y : Fin n) (j : ℕ) :=
  across (address j o.vertices x) (address j o.vertices y)

theorem at_most_once (o : Order (Fin n)) (x y : Fin n) :
    (∑ j ∈ range (depth o), if keeps o x y j then 1 else 0 : ℕ) ≤ 1 := by
  rw [← card_filter]
  refine card_le_one.mpr fun j hj k hk => ?_
  have ha := (across_iff j o.nodup (o.mem x) (o.mem y)).mp (mem_filter.mp hj).2
  have hb := (across_iff k o.nodup (o.mem x) (o.mem y)).mp (mem_filter.mp hk).2
  have hx := List.mem_toFinset.mpr (o.mem x)
  rcases lt_trichotomy j k with hl|he|hr
  · exact (disjoint_left.mp (different o.nodup hx hl) ha hb).elim
  · exact he
  · exact (disjoint_left.mp (different o.nodup hx hr) hb ha).elim

theorem row_kept (o : Order (Fin n)) (x : Fin n) (ys : List (Fin n)) :
    (∑ j ∈ range (depth o), (ys.filter fun y => keeps o x y j).length) ≤ ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have he (j : ℕ) :
        ((y::ys).filter fun t => keeps o x t j).length =
          (ys.filter fun t => keeps o x t j).length + (if keeps o x y j then 1 else 0) := by
      cases h : keeps o x y j <;> simp [List.filter_cons,h]
    simp only [he,sum_add_distrib,List.length_cons]
    exact Nat.add_le_add ih (at_most_once o x y)

theorem total_kept (o : Order (Fin n)) (N : Input n) :
    (∑ j ∈ range (depth o), Arena.entries (layer N (address j o.vertices))) ≤ Arena.entries N := by
  unfold Arena.entries
  rw [sum_comm]
  exact sum_le_sum fun x _ => row_kept o x (N x)

end DyadicRank.MomentLevel
