import MathProofs.ATSPCore.CellBlocks
import MathProofs.ATSPCore.CellNet
import MathProofs.ATSPCore.CodeBits
import Mathlib.Data.Nat.Bitwise

/-! Construction of a program on cells. A program with at most `k` instructions
over inputs `I` and outputs `O` is stored as its dense image `Meter.image`,
one cell per bit of `ImageBits I O k`. Its blueprint names each operand by two
tags and a binary index: the number of the input under `enc`, or the offset of
the register. The emitter is fixed by the two widths and the input order. From
any store holding the blueprint it writes the image into the code cells, one
block per code bit, each within `max (w+3) (q+2)` steps, and touches no other
cell. By `image_unique` the written cells determine the program. -/
namespace ATSPCore.Build
open Circuit ATSPCore.Meter
open ATSPCore.Cells

/-- The bit of a natural number. -/
def bit (b n : ℕ) : Bool := n.testBit b

/-- Two numbers below `2 ^ w` with the same `w` bits are equal. -/
lemma eq_of_bits {m n w : ℕ} (hm : m < 2 ^ w) (hn : n < 2 ^ w) (h : ∀ b < w, bit b m = bit b n) :
    m = n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < w
  · exact h i hi
  · have p : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm p),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn p)]

/-- The equality of two numbers below `2 ^ w`, tested bit by bit. -/
lemma allOf_bits {m n w : ℕ} (hm : m < 2 ^ w) (hn : n < 2 ^ w) :
    allOf (List.finRange w) (fun b : Fin w => decide (bit b.val m = bit b.val n)) =
      decide (m = n) := by
  by_cases e : m = n
  · subst e
    rw [decide_eq_true rfl, allOf_true]
    intro b _
    exact decide_eq_true rfl
  · have h : allOf (List.finRange w) (fun b : Fin w => decide (bit b.val m = bit b.val n)) =
        false := by
      cases h : allOf (List.finRange w) (fun b : Fin w => decide (bit b.val m = bit b.val n)) with
      | false => rfl
      | true =>
        exact absurd (eq_of_bits hm hn fun b hb =>
          decide_eq_true_iff.mp ((allOf_true.mp h) ⟨b, hb⟩ (List.mem_finRange _))) e
    rw [h, decide_eq_false e]

/-- The equality of two propositions does not depend on their decision
procedures. -/
lemma decide_congr' {p p' : Prop} (h : p ↔ p') (d : Decidable p) (d' : Decidable p') :
    @decide p d = @decide p' d' := by
  by_cases e : p
  · rw [decide_eq_true e, decide_eq_true (h.mp e)]
  · rw [decide_eq_false e, decide_eq_false (fun q => e (h.mpr q))]

section Cells
variable {C : Type}

/-- A pin of the blueprint: two tags and two binary indices. The first tag says
that the pin is the constant, the second that it is an input port. If neither
is set, the pin is a register. -/
abbrev PinCells (q w : ℕ) := Bool ⊕ (Fin q ⊕ Fin w)

/-- One instruction slot: presence, four table bits and two pins. -/
abbrev SlotCells (q w : ℕ) := Unit ⊕ (Bool × Bool) ⊕ PinCells q w ⊕ PinCells q w

/-- The blueprint of a net with at most `k` instructions: one slot per
instruction and one pin per output. -/
abbrev Bp (O : Type) (k q w : ℕ) := Fin k × SlotCells q w ⊕ O × PinCells q w

/-- The code cells: the dense image of a net with at most `k` instructions. -/
abbrev Code (I O : Type) (k : ℕ) := ImageBits I O k

/-- The cells of the emitter on its own: the blueprint and the code. -/
abbrev Room (I O : Type) (k q w : ℕ) := Bp O k q w ⊕ Code I O k

set_option synthInstance.maxSize 1024 in
/-- The equality decisions of the blueprint cells and of the code cells, each
named once. -/
instance (q w : ℕ) : DecidableEq (SlotCells q w) := by infer_instance

instance [DecidableEq I] (k : ℕ) : DecidableEq (Opcode I k) := by infer_instance

instance [DecidableEq I] (k : ℕ) : DecidableEq (AddressBits I k) := by infer_instance


variable {I : Type}

/-- Whether a pin is the constant. -/
def isLow : Pin I → Bool
  | .low => true
  | _ => false

/-- Whether a pin is an input port. -/
def isInput : Pin I → Bool
  | .input _ => true
  | _ => false

/-- Whether a pin is an input port. -/
def isRegister : Pin I → Bool
  | .localBit _ => true
  | _ => false

/-- The blueprint bits of a pin. -/
def pinBits [DecidableEq I] (q w : ℕ) (enc : I → ℕ) (p : Pin I) : PinCells q w → Bool
  | .inl false => isLow p
  | .inl true => isInput p
  | .inr (.inl b) => match p with | .input i => bit b.val (enc i) | _ => false
  | .inr (.inr b) => match p with | .localBit j => bit b.val j | _ => false

/-- The blueprint bits of one instruction, or of an empty slot. -/
def slotBits [DecidableEq I] (q w : ℕ) (enc : I → ℕ) :
    Option (Instruction I) → SlotCells q w → Bool
  | i, .inl _ => i.isSome
  | none, .inr (.inl _) => false
  | none, .inr (.inr (.inl x)) => pinBits q w enc Pin.low x
  | none, .inr (.inr (.inr x)) => pinBits q w enc Pin.low x
  | some r, .inr (.inl (a, b)) => r.table a b
  | some r, .inr (.inr (.inl x)) => pinBits q w enc r.a x
  | some r, .inr (.inr (.inr x)) => pinBits q w enc r.b x

/-- The blueprint of a net: its instructions with binary indices, and its read
map. -/
def blueprint [DecidableEq I] (enc : I → ℕ) (c : Net I O) (k q w : ℕ) : Bp O k q w → Bool
  | .inl (j, x) => slotBits q w enc (c.ops[j.val]?) x
  | .inr (o, x) => pinBits q w enc (c.read o) x

/-- The cells `pc` hold the blueprint of the pin `p`. -/
def Holds [DecidableEq I] {q w : ℕ} (s : Store C) (pc : PinCells q w → C) (enc : I → ℕ) (p : Pin I) :
    Prop := ∀ x, s (pc x) = pinBits q w enc p x

section
variable {k : ℕ}

/-- The dense address of a pin, as the image stores it. -/
def addrOf [DecidableEq I] : Pin I → AddressBits I k → Bool
  | .input i', .inl i => decide (i' = i)
  | .localBit n, .inr j => decide (n = j.val)
  | _, _ => decide False

/-- The image stores the dense address of a pin. -/
lemma address_eq [DecidableEq I] (k : ℕ) (p : Pin I) (x : AddressBits I k) :
    Meter.address k p x = addrOf p x := by
  unfold Meter.address
  cases p <;> cases x <;> exact decide_congr' (by simp) _ _

end

/-- The value of the register line `j` of a pin held on the cells `pc`. -/
def regValue {q w : ℕ} (pc : PinCells q w → C) (s : Store C) (j : ℕ) : Bool :=
  (allOf (List.finRange w) (fun b : Fin w => decide (s (pc (.inr (.inr b))) = bit b.val j)) &&
    !s (pc (.inl false)) && !s (pc (.inl true)))

/-- The value of the input line `i` of a pin held on the cells `pc`. -/
def inpValue {q w : ℕ} (pc : PinCells q w → C) (s : Store C) (e : ℕ) : Bool :=
  (allOf (List.finRange q) (fun b : Fin q => decide (s (pc (.inr (.inl b))) = bit b.val e)) &&
    s (pc (.inl true)))

/-- The value of an address line of a pin. -/
def addrValue {q w k : ℕ} (pc : PinCells q w → C) (enc : I → ℕ) (s : Store C) :
    AddressBits I k → Bool
  | .inl i => inpValue pc s (enc i)
  | .inr j => regValue pc s (j : ℕ)

lemma pinBits_low [DecidableEq I] (q w : ℕ) (enc : I → ℕ) (p : Pin I) :
    pinBits q w enc p (.inl false) = isLow p := by
  cases p <;> simp [pinBits]

lemma pinBits_input [DecidableEq I] (q w : ℕ) (enc : I → ℕ) (p : Pin I) :
    pinBits q w enc p (.inl true) = isInput p := by
  cases p <;> simp [pinBits]

/-- The register lines of a valid pin are its dense register address. -/
lemma regValue_register {k q w : ℕ} [DecidableEq I] {p : Pin I} {pc : PinCells q w → C}
    {s : Store C} (enc : I → ℕ) (hs : Holds s pc enc p) (hp : p.valid k) (hk : k ≤ 2 ^ w)
    (j : Fin k) : regValue pc s (j : ℕ) = addrOf p (.inr j) := by
  have h0 := hs (.inl false)
  have h1 := hs (.inl true)
  rw [pinBits_low] at h0
  rw [pinBits_input] at h1
  cases p with
  | low =>
    simp [isLow] at h0
    rw [regValue, h0]
    simp [addrOf]
  | input i =>
    simp [isInput] at h1
    rw [regValue, h1]
    simp [addrOf]
  | localBit n =>
    have hn : n < k := hp
    have hb : ∀ b : Fin w, s (pc (.inr (.inr b))) = bit b.val n := fun b => by
      rw [hs (.inr (.inr b)), pinBits]
    simp [isInput] at h1
    simp [isLow] at h0
    rw [regValue, allOf_congr (fun b _ => by rw [hb b]),
      allOf_bits (lt_of_lt_of_le hn hk) (lt_of_lt_of_le j.isLt hk), h0, h1]
    simp [addrOf]

/-- The input lines of a valid pin are its dense input address. -/
lemma inpValue_input {k q w : ℕ} [DecidableEq I] {p : Pin I} {pc : PinCells q w → C} {s : Store C}
    (enc : I → ℕ) (henc : ∀ i, enc i < 2 ^ q) (hinj : Function.Injective enc)
    (hs : Holds s pc enc p) (i : I) :
    inpValue pc s (enc i) = addrOf p (Sum.inl i : AddressBits I k) := by
  have h1 := hs (.inl true)
  rw [pinBits_input] at h1
  cases p with
  | low =>
    simp [isInput] at h1
    rw [inpValue, h1]
    simp [addrOf]
  | localBit n =>
    simp [isInput] at h1
    rw [inpValue, h1]
    simp [addrOf]
  | input i' =>
    simp [isInput] at h1
    have hb : ∀ b : Fin q, s (pc (.inr (.inl b))) = bit b.val (enc i') := fun b => by
      rw [hs (.inr (.inl b)), pinBits]
    rw [inpValue, h1, allOf_congr (fun b _ => by rw [hb b]), allOf_bits (henc i') (henc i)]
    have e : decide (enc i' = enc i) = decide (i' = i) := by
      by_cases h : i' = i
      · subst h; simp
      · rw [decide_eq_false (fun m => h (hinj m)), decide_eq_false h]
    rw [e]
    simp [addrOf]

/-- The values of the address lines depend only on the pin's cells. -/
lemma addrValue_congr {q w k : ℕ} {pc : PinCells q w → C} {s t : Store C} (h : ∀ x, s (pc x) = t (pc x))
    (x : AddressBits I k) : addrValue pc enc s x = addrValue pc enc t x := by
  cases x with
  | inl i =>
    simp only [addrValue, inpValue]
    rw [allOf_congr (fun b _ => by rw [h (.inr (.inl b))]), h (.inl true)]
  | inr j =>
    simp only [addrValue, regValue]
    rw [allOf_congr (fun b _ => by rw [h (.inr (.inr b))]), h (.inl false), h (.inl true)]

/-- The address lines of a valid pin are its dense address. -/
lemma addrValue_pin [DecidableEq I] {k q w : ℕ} {p : Pin I} {pc : PinCells q w → C} {s : Store C}
    (enc : I → ℕ) (henc : ∀ i, enc i < 2 ^ q) (hinj : Function.Injective enc) (hs : Holds s pc enc p)
    (hp : p.valid k) (hk : k ≤ 2 ^ w) (x : AddressBits I k) : addrValue pc enc s x = addrOf p x := by
  cases x with
  | inl i => exact inpValue_input enc henc hinj hs i
  | inr j => exact regValue_register enc hs hp hk j

end Cells

section Lines
variable {C : Type} {k : ℕ} {α : Type}

/-- The register line `j` of a pin on the cells `pc`, written into the code cell
`cl` itself: the bits of the register index equal those of `j`, and neither
tag is set. -/
def regLine (q w : ℕ) (pc : PinCells q w → C) (cl : C) (j : ℕ) : Cmd C :=
  .seq (andLits cl (List.finRange w) (fun b : Fin w => pc (.inr (.inr b)))
      (fun b => bit b.val j))
    (.seq (.gate (fun r v => r && !v) cl (pc (.inl false)) cl)
      (.gate (fun r v => r && !v) cl (pc (.inl true)) cl))

/-- The input line `i` of a pin on the cells `pc`, written into the code cell
`cl` itself: the bits of the input index equal those of `e`, and the input tag
is set. -/
def inpLine (q w : ℕ) (pc : PinCells q w → C) (cl : C) (e : ℕ) : Cmd C :=
  .seq (andLits cl (List.finRange q) (fun b : Fin q => pc (.inr (.inl b)))
      (fun b => bit b.val e))
    (.gate (fun r v => r && v) cl (pc (.inl true)) cl)

/-- The block of one address line. -/
def addrCmd (q w : ℕ) (pc : PinCells q w → C) (cl : C) (enc : I → ℕ) :
    AddressBits I k → Cmd C
  | .inl i => inpLine q w pc cl (enc i)
  | .inr j => regLine q w pc cl (j : ℕ)

lemma uses_andLits {acc : C} {l : List α} {src : α → C} {lit : α → Bool} {Q : C → Prop} :
    (andLits acc l src lit).Uses Q ↔ Q acc ∧ ∀ b ∈ l, Q (src b) := by
  change (((put true acc).Uses Q ∧
    (each l fun b => .gate (fun r v => r && (v = lit b)) acc (src b) acc).Uses Q) : Prop) ↔ _
  rw [uses_each]
  constructor
  · intro h
    obtain ⟨⟨h1, _, _⟩, h2⟩ := h
    exact ⟨h1, fun b hb => (h2 b hb).2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h1, h1⟩, fun b hb => ⟨h1, h2 b hb, h1⟩⟩

lemma size_each_lit (acc : C) (l : List α) (src : α → C) (lit : α → Bool) :
    (each l fun b => .gate (fun r v => r && (v = lit b)) acc (src b) acc).size =
      2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [each_cons, Cmd.size, ih, List.length_cons]; omega

lemma size_andLits (acc : C) (l : List α) (src : α → C) (lit : α → Bool) :
    (andLits acc l src lit).size = 2 * l.length + 3 := by
  simp only [andLits, put, Cmd.size, size_each_lit]
  omega

lemma uses_regLine (q w : ℕ) (pc : PinCells q w → C) (cl : C) (j : ℕ) {Q : C → Prop}
    (hc : Q cl) (hp : ∀ x, Q (pc x)) : (regLine q w pc cl j).Uses Q := by
  simp [regLine, uses_andLits, Cmd.Uses, hc, hp]

lemma uses_inpLine (q w : ℕ) (pc : PinCells q w → C) (cl : C) (e : ℕ) {Q : C → Prop}
    (hc : Q cl) (hp : ∀ x, Q (pc x)) : (inpLine q w pc cl e).Uses Q := by
  simp [inpLine, uses_andLits, Cmd.Uses, hc, hp]

lemma size_regLine (q w : ℕ) (pc : PinCells q w → C) (cl : C) (j : ℕ) :
    (regLine q w pc cl j).size = 2 * w + 7 := by
  simp only [regLine, Cmd.size, size_andLits, List.length_finRange]

lemma size_inpLine (q w : ℕ) (pc : PinCells q w → C) (cl : C) (e : ℕ) :
    (inpLine q w pc cl e).size = 2 * q + 5 := by
  simp only [inpLine, Cmd.size, size_andLits, List.length_finRange]

section
variable [DecidableEq C]

theorem regLine_run {q w : ℕ} {pc : PinCells q w → C} {cl : C} (j : ℕ) (far : ∀ x, pc x ≠ cl)
    (s : Store C) :
    ∃ s', Runs (regLine q w pc cl j) s s' (w + 3) ∧ s' cl = regValue pc s j ∧
      ∀ z, z ≠ cl → s' z = s z := by
  obtain ⟨s₁, r₁, v₁, k₁⟩ := run_andLits cl (List.finRange w) (fun b : Fin w => pc (.inr (.inr b)))
    (fun b => bit b.val j) (fun b _ => far _) s
  rw [List.length_finRange] at r₁
  obtain ⟨s₂, g₁⟩ : ∃ s₂, Runs (Cmd.gate (fun r v => r && !v) cl (pc (.inl false)) cl) s₁ s₂ 1 :=
    ⟨_, Runs.gate _ _ _ _ s₁⟩
  obtain ⟨s₃, g₂⟩ : ∃ s₃, Runs (Cmd.gate (fun r v => r && !v) cl (pc (.inl true)) cl) s₂ s₃ 1 :=
    ⟨_, Runs.gate _ _ _ _ s₂⟩
  have h₂c : s₂ cl = (s₁ cl && !s₁ (pc (.inl false))) := by
    cases g₁; exact Function.update_self ..
  have h₂i : s₂ (pc (.inl true)) = s₁ (pc (.inl true)) := by
    cases g₁; exact Function.update_of_ne (far _) ..
  have k₂ : ∀ z, z ≠ cl → s₂ z = s₁ z := by
    intro z hz; cases g₁; exact Function.update_of_ne hz ..
  have h₃c : s₃ cl = (s₂ cl && !s₂ (pc (.inl true))) := by
    cases g₂; exact Function.update_self ..
  have k₃ : ∀ z, z ≠ cl → s₃ z = s₂ z := by
    intro z hz; cases g₂; exact Function.update_of_ne hz ..
  refine ⟨s₃, (r₁.seq (g₁.seq g₂)).cast (by omega), ?_, ?_⟩
  · rw [h₃c, h₂c, v₁, k₁ _ (far _), h₂i, k₁ _ (far _)]
    rfl
  · intro z hz
    rw [k₃ z hz, k₂ z hz]
    exact k₁ z hz

theorem inpLine_run {q w : ℕ} {pc : PinCells q w → C} {cl : C} (e : ℕ) (far : ∀ x, pc x ≠ cl)
    (s : Store C) :
    ∃ s', Runs (inpLine q w pc cl e) s s' (q + 2) ∧ s' cl = inpValue pc s e ∧
      ∀ z, z ≠ cl → s' z = s z := by
  obtain ⟨s₁, r₁, v₁, k₁⟩ := run_andLits cl (List.finRange q) (fun b : Fin q => pc (.inr (.inl b)))
    (fun b => bit b.val e) (fun b _ => far _) s
  rw [List.length_finRange] at r₁
  obtain ⟨s₂, g₁⟩ : ∃ s₂, Runs (Cmd.gate (fun r v => r && v) cl (pc (.inl true)) cl) s₁ s₂ 1 :=
    ⟨_, Runs.gate _ _ _ _ s₁⟩
  have h₂c : s₂ cl = (s₁ cl && s₁ (pc (.inl true))) := by
    cases g₁; exact Function.update_self ..
  have k₂ : ∀ z, z ≠ cl → s₂ z = s₁ z := by
    intro z hz; cases g₁; exact Function.update_of_ne hz ..
  refine ⟨s₂, (r₁.seq g₁).cast (by omega), ?_, ?_⟩
  · rw [h₂c, v₁, k₁ _ (far _)]
    rfl
  · intro z hz
    rw [k₂ z hz]
    exact k₁ z hz

/-- One address line runs from any store within the block bound, touching only
its own code cell. -/
theorem addr_run (q w : ℕ) (pc : PinCells q w → C) (cl : C) (enc : I → ℕ)
    (far : ∀ x, pc x ≠ cl) (x : AddressBits I k) (τ : ℕ) (hτ : max (w + 3) (q + 2) ≤ τ)
    (s : Store C) :
    ∃ s' t, Runs (addrCmd q w pc cl enc x) s s' t ∧ t ≤ τ ∧ (∀ z, z ≠ cl → s' z = s z) ∧
      s' cl = addrValue pc enc s x := by
  cases x with
  | inl i =>
    obtain ⟨s', run, val, keep⟩ := inpLine_run (enc i) far s
    exact ⟨s', q + 2, run, by omega, keep, val⟩
  | inr j =>
    obtain ⟨s', run, val, keep⟩ := regLine_run (j : ℕ) far s
    exact ⟨s', w + 3, run, by omega, keep, val⟩

end

end Lines
section Emitter
variable {C : Type} {O : Type} {k : ℕ}

/-- One code bit: an opcode bit of an instruction slot, an address line of one
of its two pins, or an address line of an output. -/
abbrev AtomSlot (I : Type) (k : ℕ) := Unit ⊕ (Bool × Bool) ⊕ AddressBits I k ⊕ AddressBits I k
abbrev Atom (I O : Type) (k : ℕ) := Fin k × AtomSlot I k ⊕ O × AddressBits I k

instance [DecidableEq I] (k : ℕ) : DecidableEq (AtomSlot I k) := by infer_instance

/-- The code cell of an atom. -/
def codeOf : Atom I O k → Code I O k
  | .inl (j, .inl _) => .inl (j, none)
  | .inl (j, .inr (.inl ab)) => .inl (j, some (.inl ab))
  | .inl (j, .inr (.inr (.inl x))) => .inl (j, some (.inr (false, x)))
  | .inl (j, .inr (.inr (.inr x))) => .inl (j, some (.inr (true, x)))
  | .inr (o, x) => .inr (o, x)

/-- The atom of a code cell. -/
def atomOf : Code I O k → Atom I O k
  | .inl (j, none) => .inl (j, .inl ())
  | .inl (j, some (.inl ab)) => .inl (j, .inr (.inl ab))
  | .inl (j, some (.inr (false, x))) => .inl (j, .inr (.inr (.inl x)))
  | .inl (j, some (.inr (true, x))) => .inl (j, .inr (.inr (.inr x)))
  | .inr (o, x) => .inr (o, x)

/-- Every code cell is that of its atom. -/
@[simp] lemma codeOf_atomOf (y : Code I O k) : codeOf (atomOf y) = y := by
  match y with
  | .inl (j, none) => rfl
  | .inl (j, some (.inl ab)) => rfl
  | .inl (j, some (.inr (false, x))) => rfl
  | .inl (j, some (.inr (true, x))) => rfl
  | .inr (o, x) => rfl

/-- Every atom is that of its code cell. -/
lemma atomOf_codeOf (a : Atom I O k) : atomOf (codeOf a) = a := by
  match a with
  | .inl (j, .inl _) => rfl
  | .inl (j, .inr (.inl ab)) => rfl
  | .inl (j, .inr (.inr (.inl x))) => rfl
  | .inl (j, .inr (.inr (.inr x))) => rfl
  | .inr (o, x) => rfl

/-- Distinct atoms have distinct code cells. -/
lemma codeOf_inj {a b : Atom I O k} (h : codeOf a = codeOf b) : a = b := by
  rw [← atomOf_codeOf a, ← atomOf_codeOf b, h]

/-- The block of one code bit: a copy of a blueprint bit, or one address line. -/
def atomCmd (q w : ℕ) (bpc : Bp O k q w → C) (clc : Code I O k → C) (enc : I → ℕ) :
    Atom I O k → Cmd C
  | .inl (j, .inl _) => copy (bpc (.inl (j, .inl ()))) (clc (.inl (j, none)))
  | .inl (j, .inr (.inl ab)) =>
      copy (bpc (.inl (j, .inr (.inl ab)))) (clc (.inl (j, some (.inl ab))))
  | .inl (j, .inr (.inr (.inl x))) =>
      addrCmd q w (fun y => bpc (.inl (j, .inr (.inr (.inl y)))))
        (clc (.inl (j, some (.inr (false, x))))) enc x
  | .inl (j, .inr (.inr (.inr x))) =>
      addrCmd q w (fun y => bpc (.inl (j, .inr (.inr (.inr y)))))
        (clc (.inl (j, some (.inr (true, x))))) enc x
  | .inr (o, x) => addrCmd q w (fun y => bpc (.inr (o, y))) (clc (.inr (o, x))) enc x

/-- The value of a code bit, read from the blueprint. -/
def atomValue (q w : ℕ) (bpc : Bp O k q w → C) (enc : I → ℕ) (s : Store C) : Atom I O k → Bool
  | .inl (j, .inl _) => s (bpc (.inl (j, .inl ())))
  | .inl (j, .inr (.inl ab)) => s (bpc (.inl (j, .inr (.inl ab))))
  | .inl (j, .inr (.inr (.inl x))) =>
      addrValue (fun y => bpc (.inl (j, .inr (.inr (.inl y))))) enc s x
  | .inl (j, .inr (.inr (.inr x))) =>
      addrValue (fun y => bpc (.inl (j, .inr (.inr (.inr y))))) enc s x
  | .inr (o, x) => addrValue (fun y => bpc (.inr (o, y))) enc s x

lemma copy_block [DecidableEq C] (a c : C) (s : Store C) :
    ∃ s' t, Runs (copy a c) s s' t ∧ t ≤ 1 ∧ (∀ z, z ≠ c → s' z = s z) ∧ s' c = s a :=
  ⟨Function.update s c (s a), 1, run_copy a c s, le_rfl,
    fun z hz => show Function.update s c (s a) z = s z from Function.update_of_ne hz ..,
    Function.update_self _ _ _⟩

/-- One block runs from any store, within the block bound, touching only its
own code cell. -/
theorem atom_run [DecidableEq C] (q w : ℕ) (bpc : Bp O k q w → C) (clc : Code I O k → C) (enc : I → ℕ)
    (far : ∀ x y, bpc x ≠ clc y) (a : Atom I O k) (τ : ℕ) (hτ : max (w + 3) (q + 2) ≤ τ)
    (s : Store C) :
    ∃ s' t, Runs (atomCmd q w bpc clc enc a) s s' t ∧ t ≤ τ ∧
      (∀ z, z ≠ clc (codeOf a) → s' z = s z) ∧
      s' (clc (codeOf a)) = atomValue q w bpc enc s a := by
  have h1 : (1 : ℕ) ≤ τ := by
    have := le_trans (le_max_right _ _) hτ
    omega
  match a with
  | .inl (j, .inl _) =>
      obtain ⟨s', t, run, ht, keep, val⟩ := copy_block _ _ s
      exact ⟨s', t, run, ht.trans h1, keep, val⟩
  | .inl (j, .inr (.inl ab)) =>
      obtain ⟨s', t, run, ht, keep, val⟩ := copy_block _ _ s
      exact ⟨s', t, run, ht.trans h1, keep, val⟩
  | .inl (j, .inr (.inr (.inl x))) =>
      obtain ⟨s', t, run, ht, keep, val⟩ :=
        addr_run q w _ _ enc (fun x => far _ _) x _ hτ s
      exact ⟨s', t, run, ht, fun z hz => keep z hz, val⟩
  | .inl (j, .inr (.inr (.inr x))) =>
      obtain ⟨s', t, run, ht, keep, val⟩ :=
        addr_run q w _ _ enc (fun x => far _ _) x _ hτ s
      exact ⟨s', t, run, ht, fun z hz => keep z hz, val⟩
  | .inr (o, x) =>
      obtain ⟨s', t, run, ht, keep, val⟩ :=
        addr_run q w _ _ enc (fun x => far _ _) x _ hτ s
      exact ⟨s', t, run, ht, fun z hz => keep z hz, val⟩

lemma size_atomCmd (q w : ℕ) (bpc : Bp O k q w → C) (clc : Code I O k → C) (enc : I → ℕ)
    (a : Atom I O k) : (atomCmd q w bpc clc enc a).size ≤ max (2 * w + 7) (2 * q + 5) := by
  match a with
  | .inl (j, .inl _) => simp [atomCmd, copy, Cmd.size]
  | .inl (j, .inr (.inl ab)) => simp [atomCmd, copy, Cmd.size]
  | .inl (j, .inr (.inr (.inl (.inl i)))) =>
      rw [atomCmd, addrCmd, size_inpLine]
      exact le_max_right _ _
  | .inl (j, .inr (.inr (.inl (.inr r)))) =>
      rw [atomCmd, addrCmd, size_regLine]
      exact le_max_left _ _
  | .inl (j, .inr (.inr (.inr (.inl i)))) =>
      rw [atomCmd, addrCmd, size_inpLine]
      exact le_max_right _ _
  | .inl (j, .inr (.inr (.inr (.inr r)))) =>
      rw [atomCmd, addrCmd, size_regLine]
      exact le_max_left _ _
  | .inr (o, .inl i) =>
      rw [atomCmd, addrCmd, size_inpLine]
      exact le_max_right _ _
  | .inr (o, .inr r) =>
      rw [atomCmd, addrCmd, size_regLine]
      exact le_max_left _ _

lemma uses_atomCmd (q w : ℕ) (bpc : Bp O k q w → C) (clc : Code I O k → C) (enc : I → ℕ)
    {Q : C → Prop} (hb : ∀ x, Q (bpc x)) (hc : ∀ y, Q (clc y)) (a : Atom I O k) :
    (atomCmd q w bpc clc enc a).Uses Q := by
  match a with
  | .inl (j, .inl _) => simp [atomCmd, copy, Cmd.Uses, hb, hc]
  | .inl (j, .inr (.inl ab)) => simp [atomCmd, copy, Cmd.Uses, hb, hc]
  | .inl (j, .inr (.inr (.inl (.inl i)))) =>
      rw [atomCmd, addrCmd]
      exact uses_inpLine _ _ _ _ _ (hc _) (fun x => hb _)
  | .inl (j, .inr (.inr (.inl (.inr r)))) =>
      rw [atomCmd, addrCmd]
      exact uses_regLine _ _ _ _ _ (hc _) (fun x => hb _)
  | .inl (j, .inr (.inr (.inr (.inl i)))) =>
      rw [atomCmd, addrCmd]
      exact uses_inpLine _ _ _ _ _ (hc _) (fun x => hb _)
  | .inl (j, .inr (.inr (.inr (.inr r)))) =>
      rw [atomCmd, addrCmd]
      exact uses_regLine _ _ _ _ _ (hc _) (fun x => hb _)
  | .inr (o, .inl i) =>
      rw [atomCmd, addrCmd]
      exact uses_inpLine _ _ _ _ _ (hc _) (fun x => hb _)
  | .inr (o, .inr r) =>
      rw [atomCmd, addrCmd]
      exact uses_regLine _ _ _ _ _ (hc _) (fun x => hb _)

/-- One block in the form of a list of blocks. -/
theorem atom_block [DecidableEq C] (q w : ℕ) (bpc : Bp O k q w → C) (clc : Code I O k → C) (enc : I → ℕ)
    (far : ∀ x y, bpc x ≠ clc y) (a : Atom I O k) (s : Store C) :
    ∃ s' t, Runs (atomCmd q w bpc clc enc a) s s' t ∧ t ≤ max (w + 3) (q + 2) ∧
      (∀ z, z ∉ ({clc (codeOf a)} : Finset C) → s' z = s z) ∧
      ∀ z ∈ ({clc (codeOf a)} : Finset C), s' z = atomValue q w bpc enc s a := by
  obtain ⟨s', t, run, ht, keep, val⟩ := atom_run q w bpc clc enc far a _ le_rfl s
  refine ⟨s', t, run, ht, fun z hz => keep z fun h => hz (Finset.mem_singleton.mpr h), ?_⟩
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  exact val

/-- The emitter: one block per code bit, in the order of `Enum`. -/
def emitCmd [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O] (q w : ℕ)
    (bpc : Bp O k q w → C) (clc : Code I O k → C) (enc : I → ℕ) : Cmd C :=
  each (Emit.Enum.items (Atom I O k)) (atomCmd q w bpc clc enc)

/-- The block values depend only on the blueprint cells. -/
lemma atomValue_congr (q w : ℕ) (bpc : Bp O k q w → C) (enc : I → ℕ) (a : Atom I O k)
    {s t : Store C} (h : ∀ x, s (bpc x) = t (bpc x)) :
    atomValue q w bpc enc s a = atomValue q w bpc enc t a := by
  match a with
  | .inl (j, .inl _) => exact h _
  | .inl (j, .inr (.inl ab)) => exact h _
  | .inl (j, .inr (.inr (.inl x))) => exact addrValue_congr (fun x => h _) x
  | .inl (j, .inr (.inr (.inr x))) => exact addrValue_congr (fun x => h _) x
  | .inr (o, x) => exact addrValue_congr (fun x => h _) x

end Emitter

section Image
variable [DecidableEq I] {C : Type} {O : Type} {k : ℕ}

omit [DecidableEq I] in
/-- An opcode bit of an empty slot is clear. -/
lemma image_none (c : Net I O) {k j : ℕ} (hj : j < k) (e : c.ops[j]? = none) (op : Opcode I k) :
    Meter.image k c (.inl (⟨j, hj⟩, op)) = false := by
  rw [Meter.image, e]
  rfl

omit [DecidableEq I] in
/-- An opcode bit of an instruction is its line. -/
lemma image_some (c : Net I O) {k j : ℕ} (hj : j < k) {r : Instruction I}
    (e : c.ops[j]? = some r) (op : Opcode I k) :
    Meter.image k c (.inl (⟨j, hj⟩, op)) = Meter.line k r op := by
  rw [Meter.image, e, Meter.slotBits]

/-- An output line of the image is the dense address of the output's pin. -/
lemma image_output (c : Net I O) (k : ℕ) (o : O) (x : AddressBits I k) :
    Meter.image k c (.inr (o, x)) = addrOf (c.read o) x := by
  rw [Meter.image, address_eq]

/-- The value of each code bit is the bit of the image. -/
lemma atomValue_image (c : Net I O) (k q w : ℕ) (enc : I → ℕ)
    (henc : ∀ i, enc i < 2 ^ q) (hinj : Function.Injective enc) (hk : c.ops.length ≤ k)
    (hw : k ≤ 2 ^ w) (s : Store C) (bpc : Bp O k q w → C)
    (hs : ∀ x, s (bpc x) = blueprint enc c k q w x) (a : Atom I O k) :
    atomValue q w bpc enc s a = image k c (codeOf a) := by
  have slot (j : Fin k) (y : SlotCells q w) :
      s (bpc (.inl (j, y))) = slotBits q w enc (c.ops[j.val]?) y := by
    rw [hs, blueprint]
  have out (o : O) (y : PinCells q w) : s (bpc (.inr (o, y))) = pinBits q w enc (c.read o) y := by
    rw [hs, blueprint]
  match a with
  | .inl (j, .inl _) =>
      cases e : c.ops[j.val]? with
      | none => rw [codeOf, atomValue, slot, e, image_none c j.isLt e]; rfl
      | some r => rw [codeOf, atomValue, slot, e, image_some c j.isLt e]; rfl
  | .inl (j, .inr (.inl (u, v))) =>
      cases e : c.ops[j.val]? with
      | none => rw [codeOf, atomValue, slot, e, image_none c j.isLt e]; rfl
      | some r => rw [codeOf, atomValue, slot, e, image_some c j.isLt e]; rfl
  | .inl (j, .inr (.inr (.inl x))) =>
      cases e : c.ops[j.val]? with
      | none =>
          have holds : Holds s (fun y => bpc (.inl (j, .inr (.inr (.inl y))))) enc Pin.low := by
            intro y
            rw [slot, e]
            rfl
          have hp : (Pin.low : Pin I).valid k := trivial
          rw [codeOf, atomValue, addrValue_pin enc henc hinj holds hp hw, image_none c j.isLt e]
          simp [addrOf]
      | some r =>
          have holds : Holds s (fun y => bpc (.inl (j, .inr (.inr (.inl y))))) enc r.a := by
            intro y
            rw [slot, e]
            rfl
          have hp : r.a.valid k := (Meter.lookup c.ok hk j e).1
          rw [codeOf, atomValue, addrValue_pin enc henc hinj holds hp hw, image_some c j.isLt e,
            Meter.line, address_eq]
  | .inl (j, .inr (.inr (.inr x))) =>
      cases e : c.ops[j.val]? with
      | none =>
          have holds : Holds s (fun y => bpc (.inl (j, .inr (.inr (.inr y))))) enc Pin.low := by
            intro y
            rw [slot, e]
            rfl
          have hp : (Pin.low : Pin I).valid k := trivial
          rw [codeOf, atomValue, addrValue_pin enc henc hinj holds hp hw, image_none c j.isLt e]
          simp [addrOf]
      | some r =>
          have holds : Holds s (fun y => bpc (.inl (j, .inr (.inr (.inr y))))) enc r.b := by
            intro y
            rw [slot, e]
            rfl
          have hp : r.b.valid k := (Meter.lookup c.ok hk j e).2
          rw [codeOf, atomValue, addrValue_pin enc henc hinj holds hp hw, image_some c j.isLt e,
            Meter.line, address_eq]
  | .inr (o, x) =>
      have holds : Holds s (fun y => bpc (.inr (o, y))) enc (c.read o) := by
        intro y
        rw [out]
      rw [codeOf, atomValue, addrValue_pin enc henc hinj holds (Emit.Pin.widen (c.valid o) hk) hw,
        image_output]

end Image

section Run
variable {C : Type} [DecidableEq C] {O : Type} {k : ℕ}

/-- The emitter writes the image of the net whose blueprint the store holds. -/
theorem emitCmd_run [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I]
    [Emit.Enum O] (c : Net I O) (k q w : ℕ) (enc : I → ℕ) (henc : ∀ i, enc i < 2 ^ q)
    (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
    (bpc : Bp O k q w → C) (clc : Code I O k → C) (inj : ∀ x y, clc x = clc y → x = y)
    (far : ∀ x y, bpc x ≠ clc y) (s : Store C) (hs : ∀ x, s (bpc x) = blueprint enc c k q w x) :
    ∃ s' t, Runs (emitCmd q w bpc clc enc) s s' t ∧
      t ≤ Fintype.card (Atom I O k) * max (w + 3) (q + 2) ∧
      (∀ y, s' (clc y) = image k c y) ∧ ∀ z, (∀ y, z ≠ clc y) → s' z = s z := by
  have gc : ∀ x ∈ Emit.Enum.items (Atom I O k), ∀ s t : Store C,
      (∀ z, (∀ y ∈ Emit.Enum.items (Atom I O k), z ∉ ({clc (codeOf y)} : Finset C)) → s z = t z) →
      ∀ (z : C), atomValue q w bpc enc s x = atomValue q w bpc enc t x := by
    intro a _ s₁ t₁ h z
    have hb : ∀ x : Bp O k q w, s₁ (bpc x) = t₁ (bpc x) := fun x =>
      h (bpc x) fun y _ hm => far x (codeOf y) (Finset.mem_singleton.mp hm)
    exact atomValue_congr q w bpc enc a hb
  have ap : ∀ x ∈ Emit.Enum.items (Atom I O k), ∀ y ∈ Emit.Enum.items (Atom I O k), x ≠ y →
      ∀ z ∈ ({clc (codeOf x)} : Finset C), z ∉ ({clc (codeOf y)} : Finset C) := by
    intro a _ b _ ne z hz hz'
    exact ne (codeOf_inj (inj _ _ ((Finset.mem_singleton.mp hz).symm.trans
      (Finset.mem_singleton.mp hz'))))
  obtain ⟨s', t, run, ht, keep, val⟩ := each_blocks (Emit.Enum.items (Atom I O k))
    (atomCmd q w bpc clc enc) (fun a => {clc (codeOf a)}) (max (w + 3) (q + 2))
    (fun a s' _ => atomValue q w bpc enc s' a) (Emit.Enum.nodup)
    (fun a _ s' => atom_block q w bpc clc enc far a s') gc ap s
  rw [Emit.Enum.count] at ht
  refine ⟨s', t, run, ht, ?_,
    fun z hz => keep z fun x _ h => hz (codeOf x) (Finset.mem_singleton.mp h)⟩
  intro y
  have full := val (atomOf y) (Emit.Enum.full _)
  rw [codeOf_atomOf y] at full
  rw [full]
  exact (atomValue_image c k q w enc henc hinj hk hw s bpc hs (atomOf y)).trans
    (by rw [codeOf_atomOf y])
  · exact Finset.mem_singleton_self _

end Run

section Instances
variable {O : Type}

/-- The equality decisions of the remaining cell types, each named once. -/
instance [DecidableEq I] [DecidableEq O] (k : ℕ) : DecidableEq (Atom I O k) := by infer_instance

instance [DecidableEq I] [DecidableEq O] (k : ℕ) : DecidableEq (Code I O k) := by infer_instance

instance [DecidableEq O] (k q w : ℕ) : DecidableEq (Bp O k q w) := by infer_instance

instance [DecidableEq I] [DecidableEq O] (k q w : ℕ) : DecidableEq (Room I O k q w) := by
  infer_instance

end Instances

section Own
variable {O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [Emit.Enum I] [Emit.Enum O]

/-- The emitter on its own cells. -/
def emitter (enc : I → ℕ) (k q w : ℕ) : Cmd (Room I O k q w) :=
  emitCmd q w (Sum.inl : Bp O k q w → Room I O k q w) (Sum.inr : Code I O k → Room I O k q w) enc

/-- The emitter writes the image of the net whose blueprint the store holds. -/
theorem cell_emit (c : Net I O) (k q w : ℕ) (enc : I → ℕ) (henc : ∀ i, enc i < 2 ^ q)
    (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
    (s : Store (Room I O k q w)) (hs : ∀ x, s (.inl x) = blueprint enc c k q w x) :
    ∃ s' t, Runs (emitter enc k q w) s s' t ∧
      t ≤ Fintype.card (Atom I O k) * max (w + 3) (q + 2) ∧
      (∀ y, s' (.inr y) = image k c y) ∧ ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z :=
  emitCmd_run c k q w enc henc hinj hk hw (Sum.inl : Bp O k q w → Room I O k q w)
    (Sum.inr : Code I O k → Room I O k q w) (fun _ _ h => Sum.inr.inj h)
    (fun _ _ h => Sum.inl_ne_inr h) s hs

end Own

section CellsOf
variable {O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]

/-- The emitter mentions only the blueprint and the code cells. -/
theorem emitter_cells (enc : I → ℕ) (k q w : ℕ) {Q : Room I O k q w → Prop}
    (hb : ∀ x : Bp O k q w, Q (Sum.inl x)) (hc : ∀ y : Code I O k, Q (Sum.inr y))
    (z : Room I O k q w) (hz : z ∈ (emitter enc k q w).cells) : Q z := by
  have h : (emitter enc k q w).Uses Q := by
    unfold emitter emitCmd
    exact uses_each.mpr fun a _ => uses_atomCmd q w _ _ enc hb hc a
  exact ((uses_cells (emitter enc k q w)).mono (fun z hz => h.cells z hz)).cells z hz

omit [DecidableEq I] [DecidableEq O] [Emit.Enum I] [Emit.Enum O] in
/-- The blocks of the emitter: one per bit of the image. -/
lemma atom_count (k : ℕ) :
    Fintype.card (Atom I O k) = netSize (Fintype.card I) (Fintype.card O) k := by
  simp only [Atom, AtomSlot, AddressBits, netSize, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_bool, Fintype.card_fin]
  ring

omit [DecidableEq I] [DecidableEq O] in
/-- The code of the emitter: one block per bit of the image. -/
lemma emitter_code (enc : I → ℕ) (k q w : ℕ) :
    (emitter (O := O) enc k q w).size ≤ netSize (Fintype.card I) (Fintype.card O) k *
      (max (2 * w + 7) (2 * q + 5) + 1) + 1 := by
  unfold emitter emitCmd
  have h := size_each (Emit.Enum.items (Atom I O k))
    (atomCmd q w (Sum.inl : Bp O k q w → Room I O k q w) (Sum.inr : Code I O k → Room I O k q w) enc)
    (k := max (2 * w + 7) (2 * q + 5)) (fun a _ => size_atomCmd q w _ _ enc a)
  rw [Emit.Enum.count, atom_count] at h
  exact h

end CellsOf

section Loaded
variable {O : Type} {k q w : ℕ}

/-- A loaded code store holds exactly one program with at most `k`
instructions. -/
theorem loaded_unique {c d : Net I O} (hc : c.ops.length ≤ k) (hd : d.ops.length ≤ k)
    {s' : Store (Room I O k q w)} (h : ∀ y, s' (.inr y) = image k c y)
    (h' : ∀ y, s' (.inr y) = image k d y) : d = c :=
  image_unique hd hc (funext fun y => by rw [← h' y, h y])

end Loaded

end ATSPCore.Build
