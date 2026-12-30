import MathProofs.HasseJump.ExpressionCoreGridBalance

/-! # Selecting a sparse set of supports in a presentation

Only forks with two nonempty children advance the phase. Across all
phases each such fork is selected once. Empty operands and unary
instructions do not change the decomposition into layers.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open Finset Exterior

variable {V K : Type} [DecidableEq V]

def advance (r i : ℕ) := if i = 0 then r else i-1

def marks (r : ℕ) : Term V K → ℕ → Finset (Finset V)
  | .empty _, _ | .leaf _ _, _ => ∅
  | .paint _ _ t, i | .link _ _ t, i => marks r t i
  | .fork u v, i =>
    if u.verts = ∅ ∨ v.verts = ∅ then marks r u i ∪ marks r v i
    else (if i = 0 then {u.verts ∪ v.verts} else ∅) ∪
      (marks r u (advance r i) ∪ marks r v (advance r i))

variable {r i : ℕ} {t : Term V K}

theorem marked {S : Finset V} (m : S ∈ marks r t i) : Occurs t S := by
  intro D g
  induction t generalizing i with
  | empty _ | leaf _ _ => simp [marks] at m
  | paint _ _ _ ih | link _ _ _ ih => exact ih m g
  | fork u v il ir =>
    rw [marks] at m
    split at m
    · exact (mem_union.mp m).elim (fun h => il h g.2.1) (fun h => ir h g.2.2)
    rcases mem_union.mp m with here | below
    · split at here
      · rw [mem_singleton.mp here]; exact g.1
      · contradiction
    exact (mem_union.mp below).elim (fun h => il h g.2.1) (fun h => ir h g.2.2)

private theorem rotate (r : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (r+1), f (advance r i) = ∑ i ∈ range (r+1), f i := by
  rw [sum_range_succ',sum_range_succ f]
  simp [advance]

theorem total (r : ℕ) (valid : t.Valid) :
    ∑ i ∈ range (r+1), (marks r t i).card ≤ t.verts.card - 1 := by
  induction t with
  | empty _ | leaf _ _ => simp [marks]
  | paint _ _ _ ih => exact ih valid
  | link _ _ _ ih => exact ih valid.1
  | fork u v il ir =>
    have left := il valid.1
    have right := ir valid.2.1
    have sep : Disjoint u.verts v.verts := disjoint_left.mpr valid.2.2
    rw [Term.verts,card_union_of_disjoint sep]
    by_cases empty : u.verts = ∅ ∨ v.verts = ∅
    · simp only [marks,ite_eq_left empty]
      refine (sum_le_sum fun _ _ => card_union_le _ _).trans ?_
      rw [sum_add_distrib]
      omega
    have a := card_pos.mpr (nonempty_iff_ne_empty.mpr (not_or.mp empty).1)
    have b := card_pos.mpr (nonempty_iff_ne_empty.mpr (not_or.mp empty).2)
    have step (i : ℕ) : (marks r (.fork u v) i).card ≤
        (if i = 0 then 1 else 0) +
        ((marks r u (advance r i)).card + (marks r v (advance r i)).card) := by
      rw [marks,ite_eq_right empty]
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_union_le _ _))
      split <;> simp
    refine (sum_le_sum fun i _ => step i).trans ?_
    rw [sum_add_distrib,sum_add_distrib,rotate r (fun i => (marks r u i).card),
      rotate r (fun i => (marks r v i).card)]
    have one : ∑ i ∈ range (r+1), (if i = 0 then 1 else 0 : ℕ) = 1 := by simp
    omega

theorem sparse (r : ℕ) (valid : t.Valid) :
    ∃ i ≤ r, (r+1) * (marks r t i).card ≤ t.verts.card - 1 := by
  obtain ⟨i,hi,least⟩ := exists_min_image (range (r+1)) (fun i => (marks r t i).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have le := (sum_le_sum least).trans (total r valid)
  rw [sum_const,card_range,smul_eq_mul] at le
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),le⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
