import MathProofs.HasseStarForest.IntervalStarHasse
import MathProofs.HasseTreedepth.Treedepth

namespace HasseStarForest.QueryDepth
open IntervalStarHasse HasseTreedepth

variable {K : ℕ} {E : Type} {P : E → Type} {D : Fin K → Type}
local notation "V" => Node K E P D

def prev : (j : ℕ) → j ≤ K → Option V
  | 0, _ => none
  | j+1, hj => some (.anchor ⟨j,hj⟩)

def parent : V → Option V
  | .anchor i => prev i.val i.isLt.le
  | .pred e _ => some (.root e)
  | .root _ | .dummy .. => prev K le_rfl

def level : V → ℕ
  | .anchor i => i.val + 1
  | .pred .. => K+2
  | .root _ | .dummy .. => K+1

theorem climbs (x : V) (j : ℕ) (hj : j ≤ K) (hx : parent x = prev j hj)
    (i : Fin K) (hi : i.val < j) : Anc parent x (.anchor i) := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    let a : V := .anchor ⟨j,hj⟩
    have h : Anc parent x a := Relation.ReflTransGen.single hx
    by_cases eq : i.val = j
    · exact (show a = .anchor i from congrArg Node.anchor (Fin.ext eq.symm)) ▸ h
    exact Relation.ReflTransGen.trans h (ih a (by omega) rfl (by omega))

variable (src : E → Fin K) (dst : E → Option (Fin K))

theorem comparable {x y : V} (h : Generator src dst x y) :
    Anc parent x y ∨ Anc parent y x := by
  cases h with
  | anchorNext => exact .inr (Relation.ReflTransGen.single rfl)
  | enters => exact .inr (climbs _ K le_rfl rfl _ (Fin.isLt _))
  | exits => exact .inl (climbs _ K le_rfl rfl _ (Fin.isLt _))
  | ownPred => exact .inl (Relation.ReflTransGen.single rfl)
  | dummyIn => exact .inl (climbs _ K le_rfl rfl _ (Fin.isLt _))

def adj : V → V → Prop := HasseAdj (Relation.TransGen (Generator src dst))

def forest : ElimForest V (adj src dst) (K+2) where
  parent := parent
  depth := level
  depth_le x := by cases x <;> simp [level] <;> omega
  depth_root x := by
    have aux (j : ℕ) (hj : j ≤ K) (h : (prev j hj : Option V) = none) : j = 0 := by
      cases j <;> simp_all [prev]
    cases x <;> simp only [parent, level] <;> intro h
    · rw [aux _ _ h]
    · rw [aux _ _ h]
    · contradiction
    · rw [aux _ _ h]
  depth_parent x y := by
    have aux (j : ℕ) (hj : j ≤ K) (h : prev j hj = some y) : j = level y := by
      cases j with
      | zero => contradiction
      | succ j => cases Option.some.inj h; rfl
    cases x <;> simp only [parent, level] <;> intro h
    · exact congrArg Nat.succ (aux _ _ h)
    · exact congrArg Nat.succ (aux _ _ h)
    · cases Option.some.inj h; rfl
    · exact congrArg Nat.succ (aux _ _ h)
  comparable x y h := (hasseAdj_transGen h).elim (comparable src dst)
    fun h' => (comparable src dst h').symm

theorem depth : TreedepthLE (adj (P := P) (D := D) src dst) (K+2) := ⟨forest src dst⟩

end HasseStarForest.QueryDepth
