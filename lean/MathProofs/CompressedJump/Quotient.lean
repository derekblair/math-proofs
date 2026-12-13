import MathProofs.CompressedJump.TableRanges

/-! # Cubic transitive closure and reduction on the quotient -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

def pivot (r : α → α → Bool) (k x y : α) := r x y || (r x k && r k y)

def close (edge : α → α → Bool) : List α → α → α → Bool
  | [] => edge
  | k :: ks => pivot (close edge ks) k

def reduce (types : List α) (r : α → α → Bool) (x y : α) :=
  r x y && types.all (fun k => !(r x k && r k y))

def Paths (e : α → α → Bool) := Relation.TransGen (fun x y => e x y = true)

theorem trans_at (e : α → α → Bool) (ks : List α) :
    ∀ k ∈ ks, ∀ x y, close e ks x k → close e ks k y → close e ks x y := by
  induction ks with
  | nil => simp
  | cons a ks ih =>
    intro k m x y
    simp only [close,pivot,Bool.or_eq_true,Bool.and_eq_true]
    intro l r
    rcases List.mem_cons.mp m with eq | m
    · subst k
      exact .inr ⟨l.elim id And.left,r.elim id And.right⟩
    rcases l with l | ⟨l,p⟩ <;> rcases r with r | ⟨q,r⟩
    · exact .inl (ih k m _ _ l r)
    · exact .inr ⟨ih k m _ _ l q,r⟩
    · exact .inr ⟨l,ih k m _ _ p r⟩
    · exact .inr ⟨l,r⟩

theorem closure (e : α → α → Bool) (types : List α) (all : ∀ x, x ∈ types) (x y : α) :
    close e types x y = true ↔ Paths e x y := by
  have sound (ks : List α) (i j) : close e ks i j → Paths e i j := by
    induction ks generalizing i j with
    | nil => exact fun h => .single h
    | cons k ks ih =>
      simp only [close,pivot,Bool.or_eq_true,Bool.and_eq_true]
      rintro (h | ⟨l,r⟩)
      · exact ih _ _ h
      · exact (ih _ _ l).trans (ih _ _ r)
  have keep (i j) (h : e i j = true) (ks : List α) : close e ks i j := by
    induction ks with
    | nil => exact h
    | cons k ks ih => simp [close,pivot,ih]
  refine ⟨sound _ _ _,fun h => ?_⟩
  induction h with
  | single h => exact keep _ _ h _
  | tail _ h ih => exact trans_at e types _ (all _) _ _ ih (keep _ _ h _)

structure OrderTables (α : Type*) where
  lt : α → α → Bool
  le : α → α → Bool
  covers : α → α → Bool

/-- Two alternating matrices suffice for the pivot updates.
The final pass also writes the non-strict order and the covers. -/
def matrix (q : Nat) (body : Plan) :=
  block [alloc] ▷ pass q (block [alloc,write] ▷ pass q (body ▷ block [write]))

def closurePlan (q : Nat) :=
  lengthOf q ▷ pass q (matrix q (relation ▷ relation ▷ relation ▷ block [logic,logic])) ▷
    matrix q (relation ▷ block [test,logic]) ▷
    matrix q (relation ▷ pass q (relation ▷ relation ▷ block [logic,logic,branch]) ▷ block [logic])

def orders [DecidableEq α] (types : List α) (e : α → α → Bool) : Job (OrderTables α) :=
  let lt := close e types
  ⟨⟨lt,fun a b => lt a b || decide (a = b),reduce types lt⟩,closurePlan types.length⟩

theorem closure_cost (q : Nat) : cost (closurePlan q) ≤ 100*cube q := by
  simp only [closurePlan,lengthOf,matrix,pass_cost,relation,cost,List.length_cons,List.length_nil]
  rw [cube_expand]
  simp only [Nat.mul_add,← Nat.mul_assoc]
  rw [Nat.mul_assoc (100*q) q q,Nat.mul_assoc 100 q (q*q),← Nat.mul_assoc q q q,Nat.mul_assoc (100*3) q q]
  omega

variable [PartialOrder α] [DecidableEq α] {types : List α} {e : α → α → Bool}

/-- Valid graph presentations may include transitive edges. -/
def Presents (e : α → α → Bool) := ∀ a b, Paths e a b ↔ a < b

theorem order_spec (all : ∀ a, a ∈ types) (graph : Presents e) (x y : α) :
    let t := (orders types e).val
    (t.lt x y = true ↔ x < y) ∧ (t.le x y = true ↔ x ≤ y) ∧
    (t.covers x y = true ↔ x < y ∧ ¬∃ z, x < z ∧ z < y) := by
  have lt (a b) := (closure e types all a b).trans (graph a b)
  simp only [orders,reduce,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,Bool.not_eq_true',lt]
  refine ⟨trivial,⟨fun h => h.elim LT.lt.le Eq.le,fun h => lt_or_eq_of_le h⟩,and_congr_right fun _ => ?_⟩
  constructor
  · rintro h ⟨z,l,r⟩
    have bad := h z (all z)
    simp [(lt _ _).mpr l,(lt _ _).mpr r] at bad
  · intro h z _
    cases a : close e types x z <;> cases b : close e types z y <;> try rfl
    exact (h ⟨z,(lt _ _).mp a,(lt _ _).mp b⟩).elim

end CompressedJump.Scheduler.Fast.RAM
