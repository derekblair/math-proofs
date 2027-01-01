import MathProofs.DyadicRank.StoredWalkFormula

/-! One expression for all collision words and all moduli. A vacant row
selects the extra anchor. The copy in the left endpoint row supplies
a permanent zero, including when there are no active pairs. -/
namespace DyadicRank.StoredBody
open StoredWalk
variable {n p : Nat}

def width (p n : Nat) := (p+2)*(2*n)
def first (p n : Nat) := 1+2*width p n
def index (n i x : Nat) := i*(2*n)+x
def loc (n i x : Nat) := 1+2*index n i x

def factor (a : Fin n) (zs : List (Fin n)) (i : Fin p) :=
  chain false (fun z : Fin n => .port (loc n (i.val+2) z.val))
    (.port (loc n (i.val+2) (n+a.val))) zs

def endpoints (t : Pair n) : Expr :=
  .join true (.port (loc n 0 t.1.val)) (.port (loc n 1 t.2.1.val))

def piece (p : Nat) (a : Fin n) (t : Pair n) :=
  chain true (factor a t.2.2) (endpoints t) (List.finRange p)

def formula (p : Nat) (N : Graph n) (a : Fin n) :=
  chain false (piece p a) (.port (loc n 0 (n+a.val))) (work N)

theorem index_lt {i x : Nat} (hi : i < p+2) (hx : x < 2*n) :
    index n i x < width p n := by
  have h := Nat.mul_le_mul_right (2*n) hi
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) h

theorem loc_fit {i x : Nat} (hi : i < p+2) (hx : x < 2*n) :
    input (first p n) (loc n i x) := by
  have := index_lt hi hx
  unfold input first loc
  omega

theorem formula_fits (p : Nat) (N : Graph n) (a : Fin n) :
    fits (first p n) (formula p N a) := by
  unfold formula
  refine chain_fits _ (loc_fit (by omega) (by omega)) fun t => ?_
  unfold piece
  refine chain_fits _ ?_ fun i => ?_
  · exact ⟨loc_fit (by omega) (by omega), loc_fit (by omega) (by omega)⟩
  · unfold factor
    exact chain_fits _ (loc_fit (by omega) (by omega)) fun z => loc_fit (by omega) (by omega)

def generate (p : Nat) (N : Graph n) (a : Fin n) :=
  emit (first p n) (formula p N a) []

theorem generate_spec {K : Type} (op : Bool → K → K → K) (v : Nat → K)
    (p : Nat) (N : Graph n) (a : Fin n) :
    let t := generate p N a
    legal (first p n) t.1 ∧ live (first p n) t.1 t.2 ∧
      read op v (first p n) t.1 t.2 = eval op v (formula p N a) := by
  obtain ⟨h,_,ho,he⟩ := emit_spec op v (formula_fits p N a) (t := []) trivial
  exact ⟨h,ho,he⟩

end DyadicRank.StoredBody
