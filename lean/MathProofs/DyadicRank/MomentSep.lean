import MathProofs.DyadicRank.MomentJointFindSide

/-! An arbitrary separator. Keep all vertices in the given order.
An arc internal to the separator can occur in all three inputs. -/
namespace DyadicRank.MomentSep
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n}

def star (N : Input n) (S : Finset (Fin n)) : Input n :=
  fun x => (N x).filter fun y => decide (x ∈ S ∨ y ∈ S)

def side (N : Input n) (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) : Input n :=
  fun x => (N x).filter fun y => decide ((x ∈ S ∨ f x = b) ∧ (y ∈ S ∨ f y = b))

theorem mem_star (N : Input n) (S : Finset (Fin n)) (x y : Fin n) :
    y ∈ star N S x ↔ y ∈ N x ∧ (x ∈ S ∨ y ∈ S) := by
  simp only [star,List.mem_filter,decide_eq_true_eq]

theorem mem_side (N : Input n) (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) (x y : Fin n) :
    y ∈ side N S f b x ↔ y ∈ N x ∧ (x ∈ S ∨ f x = b) ∧ (y ∈ S ∨ f y = b) := by
  simp only [side,List.mem_filter,decide_eq_true_eq]

theorem star_le (N : Input n) (S : Finset (Fin n)) : Arena.entries (star N S) ≤ Arena.entries N :=
  Finset.sum_le_sum fun _ _ => List.length_filter_le _ _

theorem side_le (N : Input n) (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) :
    Arena.entries (side N S f b) ≤ Arena.entries N :=
  Finset.sum_le_sum fun _ _ => List.length_filter_le _ _

theorem star_loopless (hn : ∀ x, x ∉ N x) (S : Finset (Fin n)) : ∀ x, x ∉ star N S x :=
  fun x h => hn x ((mem_star _ _ _ _).mp h).1

theorem side_loopless (hn : ∀ x, x ∉ N x) (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) :
    ∀ x, x ∉ side N S f b x :=
  fun x h => hn x ((mem_side _ _ _ _ _ _).mp h).1

theorem star_symm (hu : Undirected N) (S : Finset (Fin n)) : Undirected (star N S) := by
  intro x y
  rw [mem_star,mem_star,hu x y,or_comm]

theorem side_symm (hu : Undirected N) (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) :
    Undirected (side N S f b) := by
  intro x y
  rw [mem_side,mem_side,hu x y,@and_comm (x ∈ S ∨ f x = b) (y ∈ S ∨ f y = b)]

def erase (N : Input n) (S : Finset (Fin n)) : Input n :=
  fun x => (N x).filter fun y => decide (x ∉ S ∧ y ∉ S)

def Closed (N : Input n) (S : Finset (Fin n)) (f : Fin n → Bool) :=
  ∀ x y, y ∈ N x → x ∉ S → y ∉ S → f x = f y

theorem closed_iff (N : Input n) (S : Finset (Fin n)) (f : Fin n → Bool) :
    Closed N S f ↔ MomentIsland.Closed (erase N S) f := by
  simp only [Closed,MomentIsland.Closed,erase,List.mem_filter,decide_eq_true_eq,and_imp]

end DyadicRank.MomentSep
