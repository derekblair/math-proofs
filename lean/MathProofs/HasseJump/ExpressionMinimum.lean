import MathProofs.HasseJump.ExpressionSearch
import MathProofs.HasseJump.SlotSyntaxGrid

/-! # Least palette, then fewest nodes at that palette

Stop the first time a palette succeeds. The last palette is supplied
by the upper endpoint lemma, so very small answers do not require
constructing all the larger tables.
-/

namespace HasseJump.Clique.Search
open Slots.Syntax

variable {n : ℕ} (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G]

def first : ℕ → ℕ → ℕ
  | lo, 0 => lo
  | lo, fuel+1 => if (search d G lo).isSome then lo else first (lo+1) fuel

theorem first_spec (lo fuel : ℕ) (top : Admits d G (lo+fuel)) :
    lo ≤ first d G lo fuel ∧
      ∀ k, lo ≤ k → (Admits d G k ↔ first d G lo fuel ≤ k) := by
  induction fuel generalizing lo with
  | zero =>
    rw [first]
    exact ⟨le_rfl,fun _ le => ⟨fun _ => le,fun _ => top.mono le⟩⟩
  | succ fuel ih =>
    rw [first]
    cases e : search d G lo with
    | some t =>
      have ok : Admits d G lo := ⟨t,(found e).1⟩
      change lo ≤ lo ∧ ∀ k, lo ≤ k → (Admits d G k ↔ lo ≤ k)
      exact ⟨le_rfl,fun _ le => ⟨fun _ => le,fun _ => ok.mono le⟩⟩
    | none =>
      have bad := search_none.mp e
      have next : Admits d G (lo+1+fuel) := by
        rw [show lo+1+fuel = lo+(fuel+1) by omega]
        exact top
      obtain ⟨lower,eq⟩ := ih (lo+1) next
      change lo ≤ first d G (lo+1) fuel ∧
        ∀ k, lo ≤ k → (Admits d G k ↔ first d G (lo+1) fuel ≤ k)
      refine ⟨by omega,fun k le => ?_⟩
      by_cases same : k = lo
      · subst k
        exact ⟨fun h => (bad h).elim,fun h => by omega⟩
      · exact eq k (by omega)

def least := first d G 0 (n+1)

def minimum : Source :=
  let k := least d G
  (k,n,((search d G k).map named).getD [])

variable (irr : ∀ x, ¬ G x x) (symm : d = false → ∀ x y, G x y → G y x)

include irr symm in
theorem least_iff (k : ℕ) : Admits d G k ↔ least d G ≤ k := by
  have top : Admits d G (0+(n+1)) := by
    rw [zero_add]
    exact cap G irr symm
  exact (first_spec d G 0 (n+1) top).2 k (Nat.zero_le _)

include irr symm in
theorem minimum_spec :
    let k := least d G
    k ≤ n+1 ∧ (∀ j, Admits d G j ↔ k ≤ j) ∧
      ∃ t : Term (Fin n) (Fin k), t.Presents d G ∧ minimum d G = source t ∧
        (named t).length ≤ horizon n ∧
        ∀ u : Term (Fin n) (Fin k), u.Presents d G → t.nodes ≤ u.nodes := by
  have eq := least_iff d G irr symm
  have ok := (eq _).mpr (le_refl (least d G))
  refine ⟨(eq _).mp (cap G irr symm),eq,?_⟩
  cases e : search d G (least d G) with
  | none => exact ((search_none.mp e) ok).elim
  | some t =>
    obtain ⟨p,len,short⟩ := search_spec e
    refine ⟨t,p,?_,len,short⟩
    simp only [minimum,e,source] <;> rfl

end HasseJump.Clique.Search
