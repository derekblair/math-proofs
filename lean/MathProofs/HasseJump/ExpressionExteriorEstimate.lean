import MathProofs.HasseJump.ExpressionExteriorScreen
import MathProofs.HasseJump.ExpressionAssemblyFPT

/-! # A computable factor two estimate before starting the palette search -/

namespace HasseJump.Clique.Search.Exterior.Screen
open HasseTreedepth Param Finset
open Frontier.Transfer.Traversal (seek seek_spec)
open Profiles (target)

variable {d : Bool} {q : Input} {b k : ℕ}

private theorem relax {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] {D : Finset V → Prop} {S : Finset V}
    (h : Layout G D b S) (le : b ≤ k) : Layout G D k S := by
  induction h with
  | base root small => exact .base root small
  | split _ _ root a c sep pair il ir => exact .split il ir root a c sep (pair.trans le)

def viable (d : Bool) (q : Input) := test d q.1 q.2 q.1.code.N

theorem viable_iff : viable d q = true ↔ ∃ k, AdmitsOn d q.1 q.2 k := by
  rw [viable,test_iff]
  constructor
  · exact fun h => ⟨_,h.admits (Nat.succ_pos _) (Nat.le_succ _)⟩
  · rintro ⟨k,h⟩
    exact relax h.layout (min_le_right _ _)

def estimate (d : Bool) (q : Input) :=
  bif viable d q then max 1 (seek (test d q.1 q.2) q.1.code.N 0) else 0

theorem zero_iff : estimate d q = 0 ↔ (solve d q).2.2 = [] := by
  rw [failure_iff,← viable_iff (d := d) (q := q),estimate]
  cases viable d q <;> simp <;> omega

theorem bounds (h : AdmitsOn d q.1 q.2 k) :
    winner d q ≤ estimate d q ∧ estimate d q ≤ winner d q + winner d q ∧
    AdmitsOn d q.1 q.2 (estimate d q) := by
  have ok := success (q := q) h
  have pos := (Parts.width_pos q.1 d).trans_le ok.lower
  have first := seek_spec (test d q.1 q.2) q.1.code.N 0
    (min (winner d q + winner d q) q.1.code.N) (Nat.zero_le _) (by omega)
    (test_iff.mpr ok.layout)
  have hit : viable d q = true := viable_iff.mpr ⟨k,h⟩
  rw [estimate,hit,Bool.cond_true]
  have witness : AdmitsOn d q.1 q.2 (max 1 (seek (test d q.1 q.2) q.1.code.N 0)) :=
    (test_iff.mp first.2).admits (le_max_left 1 _) (le_max_right 1 _)
  exact ⟨winner_le (q := q) witness,max_le (by omega) (first.1.trans (min_le_left _ _)),witness⟩

theorem positive (e : 0 < estimate d q) : AdmitsOn d q.1 q.2 (estimate d q) := by
  have yes : viable d q = true := by
    cases h : viable d q with
    | true => rfl
    | false => simp [estimate,h] at e
  obtain ⟨_,h⟩ := viable_iff.mp yes
  exact (bounds (q := q) h).2.2

end HasseJump.Clique.Search.Exterior.Screen
