import MathProofs.DyadicRank.FactorTree

/-! Once the integer hierarchy is prepared, its common denominator
and every field instance are read from that hierarchy and the host
array. This stage has neither a prime bank nor a selection oracle. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Sparse Hier
variable {n : ℕ}

def product : (d : ℕ) → (vs : List (Fin n)) → Forest d vs → ℕ
  | 0, _, _ => 1
  | d+1, vs, f =>
    (product d (left vs) f.1 * product d (right vs) f.2.1) *
    ((readInt f.2.2.1.divisor).natAbs * (readInt f.2.2.2.divisor).natAbs)

def openTree (K : Type) [Field K] (v : Image n) :
    (d : ℕ) → (vs : List (Fin n)) → ℕ → Forest d vs → Store (Fin n) K d
  | 0, _, _, _ => lookup K v
  | d+1, vs, p, f =>
    let a := v.mem.read (p-1)
    let b := v.mem.read p
    ⟨openTree K v d (left vs) a.1 f.1,openTree K v d (right vs) a.2 f.2.1,
      load K v.mem b.1 (left vs) f.2.2.1,load K v.mem b.2 (right vs) f.2.2.2⟩

variable {N : Input n} {o : Order (Fin n)} {v : Image n} {p d : ℕ} {vs : List (Fin n)}

theorem product_eq (t : Represents v.mem d p (route N d vs).1) :
    product d vs (prepare (shared n) v.mem d vs p).saved = common N d vs := by
  induction d generalizing vs p with
  | zero => rfl
  | succ d ih =>
    simp only [Represents,route] at t
    simp only [prepare,product,common,ih t.2.1,ih t.2.2.1]
    exact congrArg (_ * ·) (congrArg₂ (· * ·)
      (congrArg Int.natAbs (divisor_eq t.2.2.2.1)) (congrArg Int.natAbs (divisor_eq t.2.2.2.2)))

theorem openTree_eq (K : Type) [Field K] (e : Ready o N v)
    (t : Represents v.mem d p (route N d vs).1) :
    openTree K v d vs p (prepare (shared n) v.mem d vs p).saved = buildOver K N d vs := by
  induction d generalizing vs p with
  | zero =>
    rw [openTree,buildOver]
    funext x y
    simp only [lookup,edge,e.mem]
  | succ d ih =>
    simp only [Represents,route] at t
    simp only [prepare,openTree,buildOver,ih t.2.1,ih t.2.2.1]
    have hl := load_eq K t.2.2.2.1
    have hr := load_eq K t.2.2.2.2
    unfold board at hl hr
    simp only [hl,hr]
    rfl

end DyadicRank.Cache
