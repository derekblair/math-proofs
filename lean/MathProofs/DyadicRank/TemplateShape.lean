import MathProofs.DyadicRank.WalkFormula

/-! Specialize the collision recurrence to the arity alone. Products
of role labels are independent of the image that will be substituted.
Only a scan expands with the number of images in a discovered job. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Tape (Formula)
open Tape.Formula
variable {n p r : ℕ}

inductive Shape (p : ℕ) where
  | lit (z : ℤ)
  | endpoint (side : Bool)
  | scan (row : Formula (Fin p))
  | join (mul : Bool) (left right : Shape p)

def endpoint (j : Key n) (side : Bool) : Role p × Fin n :=
  (.inl side,if side then j.2 else j.1)

def middle (a : Fin n) (i : Fin p) : Role p × Fin n := (.inr i,a)

def substRow {I J : Type} (f : I → J) : Formula I → Formula J
  | .lit z => .lit z
  | .leaf i => .leaf (f i)
  | .node m a b => .node m (substRow f a) (substRow f b)

def atVertex (u : Formula (Fin p)) (a : Fin n) : Expr n p := substRow (middle a) u

/-- Expansion is used only to compare with the tree specification. -/
def expandJob (j : Job n) : Shape p → Expr n p
  | .lit z => .lit z
  | .endpoint b => .leaf (endpoint j.1 b)
  | .scan u => collect (atVertex u) j.2
  | .join m f g => .node m (expandJob j f) (expandJob j g)

def sumShapes (f : Fin r → Shape p) : List (Fin r) → Shape p
  | [] => .lit 0
  | i::xs => .join false (sumShapes f xs) (f i)

theorem expand_sum (j : Job n) (f : Fin r → Shape p) (xs : List (Fin r)) :
    expandJob j (sumShapes f xs) = collect (fun i => expandJob j (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [sumShapes,expandJob,collect,ih]

def fuse (w : Fin (r+1) → Formula (Fin p)) (i k : Fin r) :=
  if i = k then node true (w 0) (w k.succ) else w k.succ

theorem fuse_eq (w : Fin (r+1) → Formula (Fin p)) (i : Fin r) :
    (fun k => atVertex (n := n) (fuse w i k)) = combine (fun k => atVertex (w k)) i := by
  funext k a
  by_cases h : i = k
  · rw [fuse,ite_eq_left h,combine,ite_eq_left h]
    rfl
  · rw [fuse,ite_eq_right h,combine,ite_eq_right h]

def pattern : (r : ℕ) → (Fin r → Formula (Fin p)) → Shape p
  | 0, _ => .lit 1
  | r+1, w =>
    let free := Shape.join true (.scan (w 0)) (pattern r (fun k => w k.succ))
    let clashes := sumShapes (fun i => pattern r (fuse w i)) (List.finRange r)
    .join false free (.join true clashes (.lit (-1)))

theorem expand_pattern (j : Job n) (r : ℕ) (w : Fin r → Formula (Fin p)) :
    expandJob j (pattern r w) = injectList j.2 r (fun k => atVertex (w k)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pattern,injectList]
    simp only [expandJob,expand_sum,ih,fuse_eq]

def shape (p : ℕ) : Shape p :=
  .join true (.join true (.endpoint false) (.endpoint true))
    (pattern p (fun i => .leaf i))

theorem expand_shape (p : ℕ) (j : Job n) : expandJob j (shape p) = build p j := by
  exact congrArg (fun z => node true
    (node true (.leaf (.inl false,j.1.1)) (.leaf (.inl true,j.1.2))) z)
    (expand_pattern j p (fun i => .leaf i))

end DyadicRank.Sieve.Pinned.Discovery.Template
