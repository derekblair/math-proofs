import MathProofs.HasseJump.ExpressionExteriorCap
import MathProofs.HasseJump.ExpressionExteriorRun

/-! # The first successful palette on an arbitrary guide

Stop at n+1 even for an unusable guide. In that case the final trial
returns no tape, encoded as the empty instruction list. A presentation
of the empty order still has at least one instruction.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (seek seek_spec)
open Cuts.Numeric (Masks)
open Profiles (target width)

abbrev Input := Poset × Masks

variable (d : Bool) (q : Input)

def stop (k : ℕ) := wins d q.1 q.2 k || decide (q.1.code.N+1 ≤ k)

def winner := seek (stop d q) (q.1.code.N+1) 0

def solve : Source :=
  let k := winner d q
  (k,q.1.code.N,(trial d q.1 q.2 k).getD 0 [])

theorem stopped : winner d q ≤ q.1.code.N+1 ∧ stop d q (winner d q) = true :=
  seek_spec (stop d q) (q.1.code.N+1) 0 (q.1.code.N+1) (Nat.zero_le _) (by omega) (by simp [stop])

variable {d q} {k : ℕ}

theorem winner_le (h : AdmitsOn d q.1 q.2 k) : winner d q ≤ k := by
  by_cases le : k ≤ q.1.code.N+1
  · exact (seek_spec (stop d q) (q.1.code.N+1) 0 k (Nat.zero_le _) (by omega)
      (by simp only [stop,(wins_iff _ _ _ _).mpr h,Bool.true_or])).1
  exact (stopped d q).1.trans (Nat.le_of_not_ge le)

theorem success (h : AdmitsOn d q.1 q.2 k) : AdmitsOn d q.1 q.2 (winner d q) := by
  have s := (stopped d q).2
  rw [stop,Bool.or_eq_true,wins_iff,decide_eq_true_eq] at s
  exact s.elim id h.top.mono

theorem spec (h : AdmitsOn d q.1 q.2 k) :
    width d q.1 ≤ winner d q ∧ winner d q ≤ k ∧
    (∀ j, AdmitsOn d q.1 q.2 j ↔ winner d q ≤ j) ∧
    ∃ t : Term (Fin q.1.code.N) (Fin (winner d q)), t.Presents d (target d q.1) ∧
      Guided (Listed q.2) t ∧ solve d q = source t ∧ (named t).length ≤ horizon q.1.code.N ∧
      ∀ u : Term (Fin q.1.code.N) (Fin (winner d q)), Guided (Listed q.2) u →
        u.Presents d (target d q.1) → t.nodes ≤ u.nodes := by
  have hit := success (q := q) h
  obtain ⟨t,p,g,e,l,z⟩ := shortest d q.1 hit
  exact ⟨hit.lower,winner_le (q := q) h,fun _ => ⟨winner_le (q := q),hit.mono⟩,
    t,p,g,by simp only [solve,e] <;> rfl,l,z⟩

theorem failure_iff (d : Bool) (q : Input) :
    (solve d q).2.2 = [] ↔ ¬ ∃ k, AdmitsOn d q.1 q.2 k := by
  constructor
  · rintro e ⟨k,h⟩
    obtain ⟨_,_,_,t,_,_,out,_⟩ := spec (q := q) h
    rw [out] at e
    have zero : t.nodes = 0 := (encode_length Fin.val Fin.val t).symm.trans
      (congrArg List.length (show named t = [] from e))
    cases t <;> simp [Term.nodes] at zero
  · intro no
    have f : find d q.1 q.2 (winner d q) = none := by
      cases e : find d q.1 q.2 (winner d q) with
      | none => rfl
      | some t => exact (no ⟨_,t,(found e).2.1,(found e).1⟩).elim
    simp only [solve,trial_eq,f] <;> rfl

theorem optimal (h : AdmitsOn d q.1 q.2 (width d q.1)) :
    winner d q = width d q.1 ∧
    ∃ t : Term (Fin q.1.code.N) (Fin (width d q.1)), t.Presents d (target d q.1) ∧
      solve d q = source t ∧ ∀ u : Term (Fin q.1.code.N) (Fin (width d q.1)),
        Guided (Listed q.2) u → u.Presents d (target d q.1) → t.nodes ≤ u.nodes := by
  have e := Nat.le_antisymm (winner_le (q := q) h) (success (q := q) h).lower
  obtain ⟨t,p,_,eq,_,z⟩ := shortest d q.1 h
  exact ⟨e,t,p,by simp only [solve,e,eq] <;> rfl,z⟩

end HasseJump.Clique.Search.Exterior
