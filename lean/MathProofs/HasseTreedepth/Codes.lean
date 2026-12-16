import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Size

/-!
# Codes: values as trees

Running times are measured on concrete data: `BTree`, binary trees whose leaves are natural
numbers. `Code α` fixes, once and for all, how a value of `α` is written as a tree, by an
injective map `enc`:

* a natural number `n` is the leaf `n`, and a Boolean is the leaf `0` (false) or `1` (true);
* an element `i` of `Fin n` is the leaf `i`;
* a pair `(a, b)` is the node of the codes of `a` and `b`;
* a list is a chain of nodes `node a₁ (node a₂ (⋯ (leaf 0)))`;
* `Code.via f`: the code of `f a`, for an injective `f` (posets, graphs and Multicolored Clique
  instances, in `Problems.lean`, are coded as tuples of numbers and Boolean matrices).

`csize a`, the **size** of the code of `a`, counts every node and every leaf, a leaf `n` as
`n + 1` (numbers in unary). Running times are polynomial in it (`PT`, `Parameterized.lean`).
`Op` lists the arithmetic operations of a cost model, each with the cost
`(size a + size b + 1)^2` in the bit lengths of its arguments, as for schoolbook multiplication
and division.
-/

namespace HasseTreedepth

namespace Param

/-- Binary trees with natural numbers at the leaves: the data of the machine. -/
inductive BTree where
  | leaf (n : ℕ)
  | node (a b : BTree)
  deriving DecidableEq

/-- A fixed injective encoding of the values of `α` as trees. -/
class Code (α : Type) where
  /-- The code of a value. -/
  enc : α → BTree
  enc_injective : Function.Injective enc

export Code (enc enc_injective)

instance : Code ℕ := ⟨BTree.leaf, fun _ _ h => BTree.leaf.inj h⟩

instance : Code Bool where
  enc b := .leaf b.toNat
  enc_injective a b h := by cases a <;> cases b <;> simp_all

instance : Code Unit := ⟨fun _ => .leaf 0, fun _ _ _ => Subsingleton.elim _ _⟩

instance (n : ℕ) : Code (Fin n) where
  enc i := .leaf i.val
  enc_injective _ _ h := Fin.ext (BTree.leaf.inj h)

instance {α β : Type} [Code α] [Code β] : Code (α × β) where
  enc q := .node (enc q.1) (enc q.2)
  enc_injective a b h := by
    obtain ⟨h1, h2⟩ := BTree.node.inj h
    exact Prod.ext (enc_injective h1) (enc_injective h2)

/-- A list of trees as one tree. -/
def listCode : List BTree → BTree
  | [] => .leaf 0
  | x :: l => .node x (listCode l)

theorem listCode_injective : Function.Injective listCode := by
  intro l l' h
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact BTree.noConfusion h
  | cons x l ih => cases l' with
    | nil => exact BTree.noConfusion h
    | cons y l' =>
      obtain ⟨h1, h2⟩ := BTree.node.inj h
      rw [h1, ih h2]

instance {α : Type} [Code α] : Code (List α) where
  enc l := listCode (l.map enc)
  enc_injective _ _ h := List.map_injective_iff.2 enc_injective (listCode_injective h)

/-- The code of `f a`, for an injective `f`. -/
@[reducible] def Code.via {α β : Type} [Code β] (f : α → β) (hf : Function.Injective f) : Code α :=
  ⟨fun a => enc (f a), fun _ _ h => hf (enc_injective h)⟩

/-- The size of a tree: its nodes and leaves, a leaf `n` counting `n + 1`. -/
def BTree.size : BTree → ℕ
  | .leaf n => n + 1
  | .node a b => a.size + b.size + 1

/-- The size of the code of `a`. -/
def csize {α : Type} [Code α] (a : α) : ℕ := (enc a).size

section Lemmas

variable {α β : Type} [Code α] [Code β]

@[simp] theorem enc_nat (n : ℕ) : enc n = .leaf n := rfl

@[simp] theorem enc_bool (b : Bool) : enc b = .leaf b.toNat := rfl

@[simp] theorem enc_fin {n : ℕ} (i : Fin n) : enc i = .leaf i.val := rfl

@[simp] theorem enc_prod (a : α) (b : β) : enc (a, b) = .node (enc a) (enc b) := rfl

theorem enc_list (l : List α) : enc l = listCode (l.map enc) := rfl

@[simp] theorem enc_nil : enc ([] : List α) = .leaf 0 := rfl

@[simp] theorem enc_cons (a : α) (l : List α) : enc (a :: l) = .node (enc a) (enc l) := rfl

theorem one_le_size (t : BTree) : 1 ≤ t.size := by cases t <;> simp [BTree.size]

theorem one_le_csize (a : α) : 1 ≤ csize a := one_le_size _

@[simp] theorem csize_nat (n : ℕ) : csize n = n + 1 := rfl

theorem csize_bool_le (b : Bool) : csize b ≤ 2 := by cases b <;> decide

@[simp] theorem csize_prod (a : α) (b : β) : csize (a, b) = csize a + csize b + 1 := rfl

theorem csize_fst_le (q : α × β) : csize q.1 ≤ csize q := by
  rw [show csize q = csize q.1 + csize q.2 + 1 from rfl]; omega

theorem csize_snd_le (q : α × β) : csize q.2 ≤ csize q := by
  rw [show csize q = csize q.1 + csize q.2 + 1 from rfl]; omega

@[simp] theorem csize_nil : csize ([] : List α) = 1 := rfl

@[simp] theorem csize_cons (a : α) (l : List α) : csize (a :: l) = csize a + csize l + 1 := rfl

theorem csize_list (l : List α) : csize l = (l.map csize).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [csize_cons, ih, List.map_cons, List.sum_cons, List.length_cons]; omega

theorem length_le_csize (l : List α) : l.length ≤ csize l := by rw [csize_list]; omega

theorem csize_le_of_mem {l : List α} {a : α} (h : a ∈ l) : csize a ≤ csize l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [csize_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem csize_append (l l' : List α) : csize (l ++ l') + 1 = csize l + csize l' := by
  induction l with
  | nil => rw [List.nil_append, csize_nil]; omega
  | cons a l ih => rw [List.cons_append, csize_cons, csize_cons]; omega

theorem csize_flatten_le (l : List (List α)) : csize l.flatten ≤ csize l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := csize_append a l.flatten
    rw [List.flatten_cons, csize_cons]
    omega

/-- The total length of the lists of `l`, plus the length of `l`, is below the size of `l`. -/
theorem sum_length_add_length_lt_csize (l : List (List α)) :
    (l.map List.length).sum + l.length < csize l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := length_le_csize a
    rw [List.map_cons, List.sum_cons, List.length_cons, csize_cons]
    omega

theorem csize_getD_le (l : List α) (i : ℕ) (d : α) : csize (l.getD i d) ≤ csize l + csize d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some a =>
    have := csize_le_of_mem (List.mem_of_getElem? h)
    simp only [Option.getD_some]
    omega

omit [Code α] in
theorem csize_via {f : α → β} (hf : Function.Injective f) (a : α) :
    @csize α (Code.via f hf) a = csize (f a) := rfl

end Lemmas

/-! ### Arithmetic -/

/-- The arithmetic operations of a cost model. Comparisons return `1` or `0`. -/
inductive Op where
  | add | sub | mul | div | mod | lt | le | eq
  deriving DecidableEq

/-- The value of an operation; `sub` is truncated, and division by zero gives `0`. -/
def Op.eval : Op → ℕ → ℕ → ℕ
  | add, a, b => a + b
  | sub, a, b => a - b
  | mul, a, b => a * b
  | div, a, b => a / b
  | mod, a, b => a % b
  | lt, a, b => if a < b then 1 else 0
  | le, a, b => if a ≤ b then 1 else 0
  | eq, a, b => if a = b then 1 else 0

/-- The cost of an operation on `a` and `b`: quadratic in the bit lengths. -/
def Op.cost (a b : ℕ) : ℕ := (a.size + b.size + 1) ^ 2

theorem Op.cost_le (a b : ℕ) : Op.cost a b ≤ (a + b + 1) ^ 2 := by
  unfold Op.cost
  have h1 : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
  have h2 : b.size ≤ b := Nat.size_le.2 Nat.lt_two_pow_self
  exact Nat.pow_le_pow_left (by omega) 2

/-- The value of an operation is at most `(a + b + 1)^2`. -/
theorem Op.eval_le (o : Op) (a b : ℕ) : o.eval a b ≤ (a + b + 1) ^ 2 := by
  have hsq : (a + b + 1) ^ 2 = (a + b + 1) * (a + b + 1) := Nat.pow_two _
  have hab : a * b ≤ (a + b + 1) * (a + b + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hlin : a + b + 1 ≤ (a + b + 1) * (a + b + 1) := Nat.le_mul_self _
  have hdiv : a / b ≤ a := Nat.div_le_self a b
  have hmod : a % b ≤ a := Nat.mod_le a b
  cases o <;> simp only [Op.eval] <;> (try split) <;> omega

end Param

end HasseTreedepth
