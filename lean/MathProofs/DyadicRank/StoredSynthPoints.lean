import MathProofs.DyadicRank.StoredSynthTarget
import Mathlib.Data.List.ProdSigma

/-! Enumerate ordinary assignments in a fixed order. The empty
set of sites has one assignment, even on an empty host. -/
namespace DyadicRank.StoredSynth
open StoredJet (Site)
open Sieve.Pinned (Role)
variable {I : Type} {n p q : ℕ}

def sites (n p : ℕ) : List (Site n p) :=
  let roles : List (Role p) :=
    [.inl false,.inl true] ++ (List.finRange p).map Sum.inr
  roles ×ˢ List.finRange n

theorem mem_sites (i : Site n p) : i ∈ sites n p := by
  obtain ⟨j,x⟩ := i
  rcases j with (b|j)
  · cases b <;> simp [sites]
  · simp [sites]

theorem sites_length (n p : ℕ) : (sites n p).length = (2+p)*n := by
  simp only [sites,List.length_product,List.length_append,List.length_map,
    List.length_finRange,List.length_cons,List.length_nil]

variable [DecidableEq I]

def assignments (q : ℕ) : List I → List (I → ZMod q)
  | [] => [fun _ => 0]
  | i :: xs =>
    ((List.finRange q) ×ˢ assignments q xs).map fun t =>
      Function.update t.2 i (t.1.val : ZMod q)

theorem assignments_length (q : ℕ) (xs : List I) :
    (assignments q xs).length = q^xs.length := by
  induction xs with
  | nil => simp [assignments]
  | cons i xs ih =>
    simp only [assignments,List.length_map,List.length_product,List.length_finRange,ih,
      List.length_cons,pow_succ']

theorem covered [NeZero q] (x : I → ZMod q) (xs : List I) :
    ∃ y ∈ assignments q xs, ∀ j ∈ xs, y j = x j := by
  induction xs with
  | nil => rw [assignments]; exact ⟨_,List.mem_cons_self,by simp⟩
  | cons i xs ih =>
    obtain ⟨y,hy,he⟩ := ih
    let a : Fin q := ⟨(x i).val,(x i).val_lt⟩
    rw [assignments]
    refine ⟨_,List.mem_map.mpr ⟨(a,y),List.mem_product.mpr ⟨List.mem_finRange a,hy⟩,rfl⟩,?_⟩
    intro j hj
    change Function.update y i (a.val : ZMod q) j = x j
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact ZMod.natCast_zmod_val _
    · rw [Function.update_of_ne e]
      exact he j ((List.mem_cons.mp hj).resolve_left e)

theorem mem_points [NeZero q] (x : Site n p → ZMod q) :
    x ∈ assignments q (sites n p) := by
  obtain ⟨y,hy,he⟩ := covered x (sites n p)
  exact (funext fun i => he i (mem_sites i)) ▸ hy

end DyadicRank.StoredSynth
