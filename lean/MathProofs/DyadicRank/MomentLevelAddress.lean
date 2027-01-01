import MathProofs.DyadicRank.Layout

/-! At level d a vertex has d ancestor bits followed by a side
bit. Singleton subtrees keep following their right child. This
also defines the test below the last nonempty split. -/
noncomputable section
namespace DyadicRank.MomentLevel
variable {n : ℕ}

def opposite : ℕ → List (Fin n) → Fin n → Finset (Fin n)
  | 0, vs, x =>
    if x ∈ (left vs).toFinset then (right vs).toFinset else (left vs).toFinset
  | d+1, vs, x =>
    if x ∈ (left vs).toFinset then opposite d (left vs) x else opposite d (right vs) x

abbrev Addr := List Bool × Bool

def extend (b : Bool) (u : Addr) : Addr := (b :: u.1,u.2)

def address : ℕ → List (Fin n) → Fin n → Addr
  | 0, vs, x => if x ∈ (left vs).toFinset then ([],false) else ([],true)
  | d+1, vs, x =>
    if x ∈ (left vs).toFinset then extend false (address d (left vs) x)
    else extend true (address d (right vs) x)

def across (u v : Addr) : Bool := decide (u.1 = v.1 ∧ u.2 ≠ v.2)

theorem address_length (d : ℕ) (vs : List (Fin n)) (x : Fin n) :
    (address d vs x).1.length = d := by
  induction d generalizing vs with
  | zero => unfold address; split <;> rfl
  | succ d ih =>
    rw [address]
    split <;> simp only [extend,List.length_cons,ih]

theorem across_extend (b : Bool) (u v : Addr) :
    across (extend b u) (extend b v) = across u v := by
  simp [across,extend]

end DyadicRank.MomentLevel
