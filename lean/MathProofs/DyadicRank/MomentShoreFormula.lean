import MathProofs.DyadicRank.MomentShoreTip

/-! Expand only the roles crossing a split into different children.
A child with no roles returns the multiplicative identity immediately.
No input weight is inspected when constructing the formula. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset Tape.Formula Tape.Ram
variable {I V R : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
variable (N : V → List V) (E : I → I → Prop)

def build : ℕ → List V → Finset I → (I → V → Prop) → Tape.Formula (I × V)
  | 0, vs, A, M => tip N E vs.toFinset A M
  | d+1, vs, A, M =>
    if A = ∅ then .lit 1 else
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    gather A.powerset fun B =>
      gather (slates N s t B (A \ B)) fun u =>
        .node true (build d (left vs) B (child N E M t (A \ B) u))
          (build d (right vs) (A \ B) (child N E M s B u))

theorem build_simple (d : ℕ) (vs : List V) (A : Finset I) (M : I → V → Prop) :
    SimpleFormula (build N E d vs A M) := by
  induction d generalizing vs A M with
  | zero => exact tip_simple _ _ _ _ _
  | succ d ih =>
    rw [build]
    split
    · exact Or.inr (Or.inl rfl)
    · apply simple_gather
      intro B
      apply simple_gather
      intro u
      exact ⟨ih _ _ _,ih _ _ _⟩

theorem build_empty (d : ℕ) (vs : List V) (M : I → V → Prop) :
    build N E d vs ∅ M = .lit 1 := by
  cases d <;> simp [build,tip]

set_option maxHeartbeats 800000 in
theorem build_value [Fintype V] [CommRing R] (z : I × V → R) (v : V)
    (d : ℕ) (vs : List V) (A : Finset I) (M : I → V → Prop)
    (hn : vs.Nodup) (hd : vs.length ≤ 2^d) :
    value z (build N E d vs A M) = mass z v N E vs.toFinset A M := by
  induction d generalizing vs A M with
  | zero =>
    exact tip_value N E _ A M z v (vs.toFinset_card_le.trans (by simpa using hd))
  | succ d ih =>
    obtain ⟨hl,hr,hj⟩ := shores hn
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have h₂ : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    rw [build]
    split
    next h =>
      subst A
      rw [value,Int.cast_one,empty_mass]
    · rw [← Sparse.partition vs,split_mass z v N E A M hj]
      rw [value_gather]
      refine sum_congr rfl fun B _ => ?_
      rw [value_gather]
      refine sum_congr rfl fun u _ => ?_
      rw [value,ite_eq_left rfl,ih _ _ _ hl h₁,ih _ _ _ hr h₂]

def formula [Fintype V] (o : Order V) :=
  build N E (depth o) o.vertices univ (fun _ _ => True)

theorem formula_value [Fintype V] [CommRing R] (z : I × V → R) (v : V) (o : Order V) :
    value z (formula N E o) = mass z v N E univ univ (fun _ _ => True) := by
  rw [formula,depth,build_value N E z v _ _ _ _ o.nodup (Nat.le_pow_clog (by decide) _),o.covers]

end DyadicRank.MomentShore
