import MathProofs.HasseJump.SlotPrefixMask
import MathProofs.HasseJump.SlotProbeSize
import MathProofs.HasseJump.SlotSyntax

/-! # Generate a grid of anonymous expressions from the named postorder code

The machine never enumerates a dependent type of copies. It repeats
a four-instruction suffix for each marked incidence of an old vertex.
-/
namespace HasseJump.Clique.Slots.Syntax
open Binary (Word)

/-- Palette size, carrier size and named expression. -/
abbrev Source := ℕ × ℕ × Tape
abbrev Input := Source × Word

def amount (w : Word) (a b x : ℕ) (d : Bool) :=
  (bif hit w x d false then a else 0) + (bif hit w x d true then b else 0)

def replace (k : ℕ) (w : Word) (a b : ℕ) (op : OpCode) : Tape :=
  bif decide (op.1 = 1) then
    [(1,op.2.1,0)] ++ copiesCode k op.2.1 true (amount w a b op.2.2 true) ++
      copiesCode k op.2.1 false (amount w a b op.2.2 false)
  else [op]

def expand (k : ℕ) (w : Word) (a b : ℕ) (xs : Tape) : Tape :=
  xs.flatMap (replace k w a b)

def requests (q : Input) : ℕ × List (List Tape) :=
  (q.1.1 + 2, (List.range (dimension q.1.2.1 q.2 false + 1)).map fun a =>
    (List.range (dimension q.1.2.1 q.2 true + 1)).map fun b =>
      expand q.1.1 q.2 a b q.1.2.2)

variable {n k : ℕ}

def source (t : Term (Fin n) (Fin k)) : Source := (k,n,named t)

theorem amount_eq (w : Word) (a b : ℕ) (x : Fin n) (d : Bool) :
    amount w a b x.val d =
      copiesAt (marks (prefixRequest n w) false) (marks (prefixRequest n w) true) a b (x,d) := by
  have select (c : Bool) (z : ℕ) :
      (bif hit w x.val d c then z else 0) =
        (if (x,d) ∈ marks (prefixRequest n w) c then z else 0) := by
    by_cases m : (x,d) ∈ marks (prefixRequest n w) c
    · rw [(hit_iff w x d c).mpr m,ite_eq_left m,Bool.cond_true]
    · have no := Bool.eq_false_iff.mpr (mt (hit_iff w x d c).mp m)
      rw [no,ite_eq_right m,Bool.cond_false]
  exact congrArg₂ (· + ·) (select false a) (select true b)

theorem expand_eq (w : Word) (a b : ℕ) (t : Term (Fin n) (Fin k)) :
    expand k w a b (named t) = anonymous (palette k)
      (probe (copyOwner (marks (prefixRequest n w) false) (marks (prefixRequest n w) true) a b) t) := by
  unfold expand named probe
  induction t with
  | empty i => rfl
  | leaf x i =>
    rw [decorate,star_code,multiplicity_copyOwner,multiplicity_copyOwner,
      ← amount_eq,← amount_eq]
    simp [encode,replace]
  | fork l r il ir =>
    rw [encode,List.flatMap_append,List.flatMap_append,il,ir,decorate]
    rfl
  | paint i j t ih =>
    rw [encode,List.flatMap_append,ih,decorate]
    rfl
  | link i j t ih =>
    rw [encode,List.flatMap_append,ih,decorate]
    rfl

theorem expand_length {t : Term (Fin n) (Fin k)} {G : Fin n → Fin n → Prop}
    (pres : t.Presents true G) (w : Word) (a b : ℕ) :
    (expand k w a b (named t)).length =
      t.nodes + 4*(dimension n w false*a + dimension n w true*b) := by
  rw [expand_eq,anonymous,encode_length,probe_nodes _ pres,card_leafCopies,
    dimension_eq,dimension_eq]

theorem requests_shape (q : Input) :
    (requests q).2.length = dimension q.1.2.1 q.2 false + 1 ∧
    ∀ row ∈ (requests q).2, row.length = dimension q.1.2.1 q.2 true + 1 := by
  unfold requests
  refine ⟨by rw [List.length_map,List.length_range],?_⟩
  intro row hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  rw [List.length_map,List.length_range]

end HasseJump.Clique.Slots.Syntax
