import MathProofs.DyadicRank.Assembly

/-! Test a two-colouring on the raw lists. Keep the vertex type and
the original order in both calls. Each occurrence goes to exactly
one call, even when its row contains repeated neighbours. -/
namespace DyadicRank.MomentIsland
open Route (Input)
variable {n : ℕ}

def Closed (N : Input n) (f : Fin n → Bool) : Prop :=
  ∀ x y, y ∈ N x → f x = f y

def test (N : Input n) (f : Fin n → Bool) : Bool :=
  (List.finRange n).all fun x => (N x).all fun y => decide (f x = f y)

theorem test_iff (N : Input n) (f : Fin n → Bool) : test N f = true ↔ Closed N f := by
  simp only [test,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,Closed]

def part (N : Input n) (f : Fin n → Bool) (b : Bool) : Input n :=
  fun x => if f x = b then N x else []

theorem mem_part (N : Input n) (f : Fin n → Bool) (b : Bool) (x y : Fin n) :
    y ∈ part N f b x ↔ y ∈ N x ∧ f x = b := by
  by_cases h : f x = b <;> simp [part,h]

theorem loopless {N : Input n} (hn : ∀ x, x ∉ N x) (f : Fin n → Bool) (b : Bool) :
    ∀ x, x ∉ part N f b x :=
  fun x h => hn x ((mem_part N f b x x).mp h).1

theorem entries (N : Input n) (f : Fin n → Bool) :
    Arena.entries (part N f false) + Arena.entries (part N f true) = Arena.entries N := by
  unfold Arena.entries
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold part
  cases f x <;> simp

end DyadicRank.MomentIsland
