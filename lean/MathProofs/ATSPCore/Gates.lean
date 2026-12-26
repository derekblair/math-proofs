import MathProofs.ATSPCore.Chain
import MathProofs.ATSPCore.OrderPorts

/-! Explicit straight-line Boolean programs. A wire is a truth function
on the whole input domain `X` and a bank names the wires a program may
read. Every construction below is a definition that returns the
instruction list together with its size bound and its value on every
input, so each program is a function of its parameters. Stored wires
are read by name and are never recomputed. Enumerations follow `Enum`. -/
namespace ATSPCore.Circuit
open Emit

abbrev Wire (X : Type) := X → Prop

/-- Wires with names. A program addresses them by name. -/
structure Bank (X : Type) where
  Name : Type
  wire : Name → Wire X

variable {X I O : Type}

namespace Bank

/-- The bank of the members of an indexed family. -/
abbrev of (f : I → Wire X) : Bank X := ⟨I,f⟩

instance : Union (Bank X) := ⟨fun G D => ⟨G.Name ⊕ D.Name,Sum.elim G.wire D.wire⟩⟩

instance : Singleton (Wire X) (Bank X) := ⟨fun p => ⟨Unit,fun _ => p⟩⟩

/-- A name of `G` that carries the wire `p`. -/
abbrev At (G : Bank X) (p : Wire X) := {n : G.Name // G.wire n = p}

/-- Locate a wire through a pointwise equivalent one. -/
def At.congr {G : Bank X} {p q : Wire X} (a : G.At p) (e : ∀ x, p x ↔ q x) : G.At q :=
  ⟨a.1,a.2.trans (funext fun x => propext (e x))⟩

/-- The truth values of all wires of `G` at the point `x`. -/
noncomputable def bits (G : Bank X) (x : X) (n : G.Name) : Bool :=
  @decide (G.wire n x) (Classical.propDecidable _)

variable {G D : Bank X}

lemma bits_iff (x : X) (n : G.Name) : G.bits x n = true ↔ G.wire n x :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

lemma bits_eq {x : X} {n : G.Name} {o : D.Name} (e : G.wire n x ↔ D.wire o x) :
    G.bits x n = D.bits x o :=
  Bool.eq_iff_iff.mpr ((bits_iff ..).trans (e.trans (bits_iff ..).symm))

lemma union_bits (x : X) : (G ∪ D).bits x = Sum.elim (G.bits x) (D.bits x) := by
  funext n
  rcases n with n|n <;> rfl

end Bank

/-- Every located wire of `G` is located in `H`. -/
def Into (G H : Bank X) := ∀ ⦃p : Wire X⦄, G.At p → H.At p

namespace Into
variable {G D H K : Bank X}

def refl (G : Bank X) : Into G G := fun _ a => a

def trans (h : Into G H) (i : Into H K) : Into G K := fun _ a => i (h a)

def left : Into G (G ∪ D) := fun _ a => ⟨.inl a.1,a.2⟩

def right : Into D (G ∪ D) := fun _ a => ⟨.inr a.1,a.2⟩

def union (h : Into G K) (i : Into D K) : Into (G ∪ D) K := fun _ a =>
  match a with
  | ⟨.inl n,e⟩ => h ⟨n,e⟩
  | ⟨.inr n,e⟩ => i ⟨n,e⟩

def single {p : Wire X} (a : G.At p) : Into {p} G := fun _ b => ⟨a.1,a.2.trans b.2⟩

/-- Indexed banks with pointwise equivalent members share their names. -/
def of {f g : I → Wire X} (e : ∀ i x, f i x ↔ g i x) : Into (Bank.of g) (Bank.of f) :=
  fun _ a => ⟨a.1,(funext fun x => propext (e a.1 x)).trans a.2⟩

end Into

/-- An explicit program with at most `k` instructions. It reads the
bank `G` and outputs the named bank `D` at every point of the domain. -/
structure Makes (G : Bank X) (k : ℕ) (D : Bank X) where
  net : Net G.Name D.Name
  size : net.ops.length ≤ k
  eval : ∀ x, net.run (G.bits x) = D.bits x

/-- A program for a single wire. -/
abbrev Has (G : Bank X) (k : ℕ) (p : Wire X) := Makes G k {p}

namespace Makes
variable {G D H K : Bank X} {k l : ℕ}

lemma spec (h : Makes G k D) (x : X) (o : D.Name) :
    h.net.run (G.bits x) o = true ↔ D.wire o x := by
  rw [h.eval]
  exact Bank.bits_iff ..

def mono (h : Makes G k D) (e : k ≤ l) : Makes G l D := ⟨h.net,h.size.trans e,h.eval⟩

/-- Read wires that are already available, without instructions. -/
def read (h : Into D G) : Makes G 0 D :=
  ⟨Net.pass fun o => (h ⟨o,rfl⟩).1,le_rfl,fun x => funext fun o =>
    Bank.bits_eq (Iff.of_eq (congrFun (h ⟨o,rfl⟩).2 x))⟩

/-- Run `h`, then a program reading the inputs and the outputs of `h`. -/
def chain (h : Makes G k D) (a : Makes (G ∪ D) l H) : Makes G (k+l) H :=
  ⟨h.net.chain a.net,by
    rw [Net.chain_length]
    have := h.size
    have := a.size
    omega,fun x => by
    funext o
    rw [Net.chain_run,h.eval,← Bank.union_bits,a.eval]⟩

/-- Keep the inputs available next to the outputs. -/
def both (h : Makes G k D) : Makes G k (G ∪ D) := h.chain (read (Into.refl _))

/-- Read the inputs through names of a larger bank. -/
def weaken (h : Makes G k D) (i : Into G H) : Makes H k D :=
  ⟨h.net.rename fun n => (i ⟨n,rfl⟩).1,(Net.rename_length ..).trans_le h.size,fun x => by
    rw [Net.rename_run,← h.eval x]
    congr 1
    funext n
    exact Bank.bits_eq (Iff.of_eq (congrFun (i ⟨n,rfl⟩).2 x))⟩

def trans (h : Makes G k D) (a : Makes D l H) : Makes G (k+l) H := h.chain (a.weaken Into.right)

/-- Two programs side by side on the same inputs. -/
def pair (h : Makes G k D) (a : Makes G l H) : Makes G (k+l) (D ∪ H) :=
  ⟨h.net.pair a.net,by
    rw [Net.pair_length]
    have := h.size
    have := a.size
    omega,fun x => by rw [Net.pair_run,h.eval,a.eval,Bank.union_bits]⟩

/-- Select and rename outputs. -/
def out (h : Makes G k D) (i : Into H D) : Makes G k H :=
  ⟨h.net.pick fun o => (i ⟨o,rfl⟩).1,h.size,fun x => funext fun o => by
    rw [Net.pick_run,Function.comp_apply,h.eval]
    exact Bank.bits_eq (Iff.of_eq (congrFun (i ⟨o,rfl⟩).2 x))⟩

/-- Restate the members of an indexed output bank. The program is unchanged. -/
def recast {f g : I → Wire X} (h : Makes G k (Bank.of f)) (e : ∀ i x, f i x ↔ g i x) :
    Makes G k (Bank.of g) := h.out (Into.of e)

end Makes

namespace Has
variable {G H : Bank X} {p q : Wire X} {k l : ℕ}

lemma spec (h : Has G k p) (x : X) : h.net.run (G.bits x) () = true ↔ p x := Makes.spec h x ()

def input (h : G.At p) : Has G 0 p := Makes.read (Into.single h)

def lit (G : Bank X) (c : Prop) [Decidable c] : Has G 1 (fun _ => c) :=
  ⟨Net.const (decide c),le_rfl,fun x => funext fun _ =>
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (Bank.bits_iff (G := {fun _ => c}) x ()).symm)⟩

def mono (h : Has G k p) (e : k ≤ l) : Has G l p := Makes.mono h e

def convert (h : Has G k p) (e : ∀ x, p x ↔ q x) : Has G k q :=
  ⟨h.net,h.size,fun x => funext fun _ => (congrFun (h.eval x) ()).trans (Bank.bits_eq (e x))⟩

def weaken (h : Has G k p) (i : Into G H) : Has H k p := Makes.weaken h i

/-- One gate on two available wires. Its truth table is `f`. -/
def bin (h : Has G k p) (i : Has G l q) (f : Prop → Prop → Prop)
    [∀ r s : Bool, Decidable (f (r = true) (s = true))] :
    Has G (k+l+1) (fun x => f (p x) (q x)) :=
  ⟨(h.net.pair i.net).gate (fun r s => decide (f (r = true) (s = true))) (.inl ()) (.inr ()),by
    rw [Net.gate_length,Net.pair_length]
    have := h.size
    have := i.size
    omega,fun x => funext fun _ => by
    rw [Net.gate_run,Net.pair_run]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,Bank.bits_iff]
    change f (h.net.run (G.bits x) () = true) (i.net.run (G.bits x) () = true) ↔ f (p x) (q x)
    rw [propext (h.spec x),propext (i.spec x)]⟩

def neg (h : Has G k p) : Has G (k+1) (fun x => ¬ p x) :=
  ⟨h.net.gate (fun r _ => !r) () (),by
    rw [Net.gate_length]
    exact Nat.succ_le_succ h.size,fun x => funext fun _ => by
    rw [Net.gate_run]
    apply Bool.eq_iff_iff.mpr
    rw [Bank.bits_iff]
    change (!h.net.run (G.bits x) ()) = true ↔ ¬ p x
    rw [← h.spec x]
    simp⟩

end Has

def Makes.thenBit {G D : Bank X} {k l : ℕ} {p : Wire X} (h : Makes G k D)
    (i : Has (G ∪ D) l p) : Has G (k+l) p := h.chain i

section Lists
variable {G : Bank X} {k : ℕ}

/-- Stack one program per listed index. Later indices sit lower. -/
def stack [DecidableEq I] {f : I → Wire X} (h : ∀ i, Has G k (f i)) : List I → Net G.Name I
  | [] => Net.blank
  | i::l => (stack h l).extend i (h i).net

lemma stack_length [DecidableEq I] {f : I → Wire X} (h : ∀ i, Has G k (f i)) (l : List I) :
    (stack h l).ops.length ≤ l.length*k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [stack,Net.extend_length,List.length_cons,Nat.succ_mul]
    have := (h i).size
    omega

lemma stack_run [DecidableEq I] {f : I → Wire X} (h : ∀ i, Has G k (f i)) (x : X) {l : List I}
    {i : I} (m : i ∈ l) : (stack h l).run (G.bits x) i = (Bank.of f).bits x i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [stack,Net.extend_run]
    by_cases e : i = j
    · subst e
      rw [ite_eq_left rfl,(h i).eval]
      rfl
    rw [ite_eq_right e]
    exact ih ((List.mem_cons.mp m).resolve_left e)

/-- Store one wire per index, visiting the indices in the order of `Enum`. -/
def make [Fintype I] [Enum I] [DecidableEq I] (f : I → Wire X) (h : ∀ i, Has G k (f i)) :
    Makes G (Fintype.card I*k) (Bank.of f) :=
  ⟨stack h (Enum.items I),Enum.count (I := I) ▸ stack_length h _,
    fun x => funext fun (i : I) => stack_run h x (Enum.full i)⟩

/-- A disjunction over a list of indices. -/
def anyList (p : I → Wire X) (h : ∀ i, Has G k (p i)) :
    (l : List I) → Has G (l.length*(k+1)+1) (fun x => ∃ i ∈ l, p i x)
  | [] => ((Has.lit G False).convert (by simp)).mono (by simp)
  | i::l => (((h i).bin (anyList p h l) Or).convert (by simp)).mono (by
      rw [List.length_cons,Nat.succ_mul]
      omega)

def any [Fintype I] [Enum I] (p : I → Wire X) (h : ∀ i, Has G k (p i)) :
    Has G (Fintype.card I*(k+1)+1) (fun x => ∃ i, p i x) :=
  ((anyList p h (Enum.items I)).convert fun _ =>
    ⟨fun ⟨i,_,a⟩ => ⟨i,a⟩,fun ⟨i,a⟩ => ⟨i,Enum.full i,a⟩⟩).mono (by rw [Enum.count])

def every [Fintype I] [Enum I] (p : I → Wire X) (h : ∀ i, Has G k (p i)) :
    Has G (Fintype.card I*(k+2)+2) (fun x => ∀ i, p i x) :=
  (any _ fun i => (h i).neg).neg.convert (by simp)

end Lists

/-! Constructions recurse only through these two combinators. Their motives are type
families, so the specification data that they mention is erased from compiled code. -/

/-- Build along the naturals, from `0` upward. -/
def iterate {D : ℕ → Type} (base : D 0) (step : ∀ i, D i → D (i+1)) : (i : ℕ) → D i
  | 0 => base
  | i+1 => step i (iterate base step i)

/-- Build along a list, from the last entry to the first. -/
def foldList {α : Type} {D : List α → Type} (nil : D []) (cons : ∀ a l, D l → D (a::l)) :
    (l : List α) → D l
  | [] => nil
  | a::l => cons a l (foldList nil cons l)

/-- The input ports of an encoding of the domain. The bank is inlined before compilation,
so the encoding, which belongs to the specification, never reaches compiled code. -/
@[reducible, macro_inline] def given (x : X → I → Bool) : Bank X := ⟨I,fun i z => x z i = true⟩

lemma given_bits (x : X → I → Bool) (z : X) : (given x).bits z = x z :=
  funext fun _ => Bool.eq_iff_iff.mpr (Bank.bits_iff ..)

/-- A program over the input ports evaluated on the encoding of `z`. -/
theorem Makes.compiled {x : X → I → Bool} {k : ℕ} {D : Bank X} (h : Makes (given x) k D)
    (z : X) (o : D.Name) : h.net.run (x z) o = true ↔ D.wire o z := by
  rw [← given_bits x z]
  exact h.spec z o

end ATSPCore.Circuit
