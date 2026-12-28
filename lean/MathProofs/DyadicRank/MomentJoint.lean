import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.MomentTwinSymmetric

/-! A split with one shared vertex. Every raw occurrence goes to
one of two lists, including occurrences at the shared vertex. -/
namespace DyadicRank.MomentJoint
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool}

def Closed (N : Input n) (u : Fin n) (f : Fin n → Bool) : Prop :=
  ∀ x y, y ∈ N x → x ≠ u → y ≠ u → f x = f y

def test (N : Input n) (u : Fin n) (f : Fin n → Bool) : Bool :=
  (List.finRange n).all fun x => (N x).all fun y => decide (x ≠ u → y ≠ u → f x = f y)

theorem test_iff (N : Input n) (u : Fin n) (f : Fin n → Bool) :
    test N u f = true ↔ Closed N u f := by
  simp only [test,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,Closed]

def edge (u : Fin n) (f : Fin n → Bool) (x y : Fin n) := if x = u then f y else f x

def part (N : Input n) (u : Fin n) (f : Fin n → Bool) (b : Bool) : Input n :=
  fun x => (N x).filter fun y => decide (edge u f x y = b)

theorem mem_part (N : Input n) (u : Fin n) (f : Fin n → Bool) (b : Bool) (x y : Fin n) :
    y ∈ part N u f b x ↔ y ∈ N x ∧ edge u f x y = b := by
  simp only [part,List.mem_filter,decide_eq_true_eq]

theorem loopless (hn : ∀ x, x ∉ N x) (u : Fin n) (f : Fin n → Bool) (b : Bool) :
    ∀ x, x ∉ part N u f b x :=
  fun x h => hn x ((mem_part N u f b x x).mp h).1

theorem row_lengths (g : Fin n → Bool) (xs : List (Fin n)) :
    (xs.filter fun y => decide (g y = false)).length +
      (xs.filter fun y => decide (g y = true)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : g x <;> simp [h] at ih ⊢ <;> omega

theorem entries (N : Input n) (u : Fin n) (f : Fin n → Bool) :
    Arena.entries (part N u f false) + Arena.entries (part N u f true) = Arena.entries N := by
  unfold Arena.entries
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => row_lengths (edge u f x) (N x)

theorem opposite (hc : Closed N u f) {x y : Fin n} (h : y ∈ N x) :
    edge u f x y = edge u f y x := by
  by_cases hx : x = u
  · subst x
    by_cases hy : y = u
    · rw [hy]
    · rw [edge,edge,ite_eq_left rfl,ite_eq_right hy]
  · by_cases hy : y = u
    · rw [edge,edge,ite_eq_right hx,ite_eq_left hy]
    · rw [edge,edge,ite_eq_right hx,ite_eq_right hy]
      exact hc x y h hx hy

theorem undirected (hc : Closed N u f) (hu : Undirected N) (b : Bool) :
    Undirected (part N u f b) := by
  intro x y
  rw [mem_part,mem_part]
  exact ⟨fun h => ⟨(hu x y).mp h.1,(opposite hc h.1).symm.trans h.2⟩,
    fun h => ⟨(hu y x).mp h.1,(opposite hc h.1).symm.trans h.2⟩⟩

end DyadicRank.MomentJoint
