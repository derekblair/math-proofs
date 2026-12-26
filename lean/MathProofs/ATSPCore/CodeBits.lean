import MathProofs.ATSPCore.Tools

/-! A dense, lossless binary encoding of every bounded net. Each
instruction stores a presence bit, two one-hot addresses and four
truth-table bits. Unused instruction slots are zero. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

abbrev AddressBits (I : Type) (k : ℕ) := I ⊕ Fin k
abbrev Opcode (I : Type) (k : ℕ) := Option ((Bool × Bool) ⊕ Bool × AddressBits I k)
abbrev ImageBits (I O : Type) (k : ℕ) :=
  (Fin k × Opcode I k) ⊕ O × AddressBits I k

def address (k : ℕ) (p : Pin I) : AddressBits I k → Bool
  | .inl i => decide (p = .input i)
  | .inr j => decide (p = .localBit j.val)

lemma address_unique {p q : Pin I} (a : p.valid k) (b : q.valid k)
    (e : address k p = address k q) : p = q := by
  have left (i : I) : p = .input i ↔ q = .input i := by
    simpa only [address,decide_eq_decide] using congrFun e (.inl i)
  have right (j : ℕ) (hj : j < k) : p = .localBit j ↔ q = .localBit j := by
    simpa only [address,decide_eq_decide] using congrFun e (.inr ⟨j,hj⟩)
  cases p with
  | input i => exact ((left i).mp rfl).symm
  | localBit j => exact ((right j a).mp rfl).symm
  | low =>
    cases q with
    | low => rfl
    | input i => exact (left i).mpr rfl
    | localBit j => exact (right j b).mpr rfl

def line (k : ℕ) (i : Instruction I) : Opcode I k → Bool
  | none => true
  | some (.inl (a,b)) => i.table a b
  | some (.inr (false,x)) => address k i.a x
  | some (.inr (true,x)) => address k i.b x

def slotBits (k : ℕ) (i : Option (Instruction I)) :=
  match i with
  | none => fun _ : Opcode I k => false
  | some op => line k op

lemma line_unique {p q : Instruction I} (a : p.a.valid k ∧ p.b.valid k)
    (b : q.a.valid k ∧ q.b.valid k) (e : line k p = line k q) : p = q := by
  have l : p.a = q.a := address_unique a.1 b.1
    (funext fun x => congrFun e (some (.inr (false,x))))
  have r : p.b = q.b := address_unique a.2 b.2
    (funext fun x => congrFun e (some (.inr (true,x))))
  have t : p.table = q.table := funext fun x => funext fun y =>
    congrFun e (some (.inl (x,y)))
  cases p
  cases q
  congr

lemma longer {p : Pin I} (h : p.valid m) (le : m ≤ k) : p.valid k := by
  cases p with
  | localBit j => exact lt_of_lt_of_le h le
  | _ => trivial

lemma lookup {l : List (Instruction I)} (h : ordered l) (le : l.length ≤ k)
    (i : ℕ) {r : Instruction I} (e : l[i]? = some r) : r.a.valid k ∧ r.b.valid k := by
  induction l generalizing i with
  | nil => simp at e
  | cons p l ih =>
    obtain ⟨z,a,b⟩ := h
    have le' : l.length ≤ k := (Nat.le_succ _).trans le
    cases i with
    | zero =>
      simp at e
      subst r
      exact ⟨longer a le',longer b le'⟩
    | succ i => exact ih z le' i (by simpa using e)

def image (k : ℕ) (c : Net I X) : ImageBits I X k → Bool
  | .inl (i,x) => slotBits k (c.ops[i.val]?) x
  | .inr (o,x) => address k (c.read o) x

theorem image_unique {c d : Net I X} (h : c.ops.length ≤ k) (g : d.ops.length ≤ k)
    (e : image k c = image k d) : c = d := by
  have outputs : c.read = d.read := funext fun o =>
    address_unique (longer (c.valid o) h) (longer (d.valid o) g)
      (funext fun x => congrFun e (.inr (o,x)))
  have ops : c.ops = d.ops := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · have same : slotBits k c.ops[i]? = slotBits k d.ops[i]? :=
        funext fun x => congrFun e (.inl (⟨i,hi⟩,x))
      cases a : c.ops[i]? <;> cases b : d.ops[i]? <;> rw [a,b] at same
      · have := congrFun same none
        contradiction
      · have := congrFun same none
        contradiction
      exact congrArg some (line_unique (lookup c.ok h i a) (lookup d.ok g i b) same)
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  cases c
  cases d
  congr

def netSize (inputs outputs k : ℕ) := k*((2*2 + 2*(inputs+k))+1)+outputs*(inputs+k)

theorem image_size (I X : Type) [Fintype I] [Fintype X] (k : ℕ) :
    Fintype.card (ImageBits I X k) = netSize (Fintype.card I) (Fintype.card X) k := by
  simp only [ImageBits,AddressBits,Opcode,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin,Fintype.card_bool,netSize]

end ATSPCore.Meter
