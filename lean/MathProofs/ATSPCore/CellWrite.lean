import MathProofs.ATSPCore.CellEmit

/-! Writing a blueprint on cells. A *source* of a written cell is a constant
or the disjunction of a list of cells: no cell gives the constant false and
one cell a copy. `writeFrom` writes a list of cells, each from its source. It
takes one gate per constant and per copy and one gate per cell of a longer
disjunction after clearing it, and it changes no cell it does not write. The
blueprint of a program names the operands of its instructions by binary
numbers: the number of an input under an order, or the offset of a register.
Its bits are written from the tags, the table and the register offsets, which
are constants of the program, and from the numbers of the inputs, which are
read from one number cell per input and bit: one gate per bit of the
blueprint. The number cells are not computed here. The written cells hold the
blueprint bits, so the emitter of `CellEmit` then writes the image. -/
namespace ATSPCore.Cells
variable {C γ : Type}

/-- The source of a written cell: a constant, or the disjunction of a list of
cells, which is the constant false for no cell and a copy of one cell. -/
abbrev Sources (C : Type) := Bool ⊕ List C

/-- The cells a source reads. -/
def sourceCells : Sources C → List C
  | .inl _ => []
  | .inr l => l

/-- The value a source writes. -/
def sourceValue (s : Store C) : Sources C → Bool
  | .inl v => v
  | .inr l => l.any s

/-- The steps of the block of a list of cells. -/
def listTime : List C → ℕ
  | [] => 1
  | [_] => 1
  | _ :: _ :: l => l.length + 3

/-- The steps of the block of a source. -/
def sourceTime (x : Sources C) : ℕ :=
  match x with
  | .inl _ => 1
  | .inr l => listTime l

/-- The block of a list of cells: clear, copy, or take the disjunction into
the cell `c`. -/
def listBlock (c : C) : List C → Cmd C
  | [] => put false c
  | [d] => copy d c
  | d :: e :: l => orInto c (d :: e :: l) id

/-- The block of one written cell. -/
def sourceBlock (c : C) (x : Sources C) : Cmd C :=
  match x with
  | .inl v => put v c
  | .inr l => listBlock c l

/-- The block of a list of cells takes at most three steps more than the
list has cells. -/
lemma listTime_le : ∀ l : List C, listTime l ≤ l.length + 3 := by
  intro l
  cases l with
  | nil => simp [listTime]
  | cons d l =>
      cases l with
      | nil => simp [listTime]
      | cons e l => simp [listTime]

/-- The block of a source takes at most three steps more than it reads cells. -/
lemma sourceTime_le (x : Sources C) : sourceTime x ≤ (sourceCells x).length + 3 := by
  cases x with
  | inl v => simp [sourceTime, sourceCells]
  | inr l => exact listTime_le l

section
variable [DecidableEq C]

theorem listBlock_run (c : C) : ∀ (l : List C), (∀ d ∈ l, d ≠ c) → ∀ s : Store C,
    ∃ s' t, Runs (listBlock c l) s s' t ∧ t ≤ listTime l ∧ (∀ z, z ≠ c → s' z = s z) ∧
      s' c = l.any s := by
  intro l
  induction l with
  | nil =>
      intro _ s
      refine ⟨Function.update s c false, 1, run_put false c s, le_rfl,
        fun z hz => Function.update_of_ne hz .., ?_⟩
      simp
  | cons d l ih =>
      cases l with
      | nil =>
          intro _ s
          refine ⟨Function.update s c (s d), 1, run_copy d c s, le_rfl,
            fun z hz => Function.update_of_ne hz .., ?_⟩
          simp
      | cons e l =>
          intro far s
          obtain ⟨s', run, val, keep⟩ := run_orInto c (_ :: e :: l) id far s
          refine ⟨s', l.length + 3, run.cast ?_, le_rfl, keep, val⟩
          simp

/-- One written cell: its block runs from any store within the time of its
source, touches only that cell and writes the source's value. -/
theorem sourceBlock_run (c : C) (x : Sources C) (far : ∀ d ∈ sourceCells x, d ≠ c)
    (s : Store C) :
    ∃ s' t, Runs (sourceBlock c x) s s' t ∧ t ≤ sourceTime x ∧ (∀ z, z ≠ c → s' z = s z) ∧
      s' c = sourceValue s x := by
  cases x with
  | inl v =>
      exact ⟨Function.update s c v, 1, run_put v c s, le_rfl,
        fun z hz => Function.update_of_ne hz .., Function.update_self _ _ _⟩
  | inr l =>
      obtain ⟨s', t, run, ht, keep, val⟩ := listBlock_run c l far s
      exact ⟨s', t, run, ht, keep, val⟩

/-- Write each cell `tgt x`, `x ∈ l`, from its source `src x`. -/
def writeFrom (l : List γ) (tgt : γ → C) (src : γ → Sources C) : Cmd C :=
  each l fun x => sourceBlock (tgt x) (src x)

/-- A list of cells is written within the time of its widest source per
cell. No other cell changes, and each written cell holds its source's value
in the store the list started from. -/
theorem writeFrom_run (l : List γ) (tgt : γ → C) (src : γ → Sources C) (nd : l.Nodup)
    (inj : ∀ x y, tgt x = tgt y → x = y)
    (far : ∀ x ∈ l, ∀ d ∈ sourceCells (src x), ∀ y ∈ l, d ≠ tgt y) (τ : ℕ)
    (hτ : ∀ x ∈ l, sourceTime (src x) ≤ τ) (s : Store C) :
    ∃ s' t, Runs (writeFrom l tgt src) s s' t ∧ t ≤ l.length * τ ∧
      (∀ x ∈ l, s' (tgt x) = sourceValue s (src x)) ∧
      ∀ z, (∀ x ∈ l, tgt x ≠ z) → s' z = s z := by
  have h : ∀ x ∈ l, ∀ s : Store C,
      ∃ s' t, Runs (sourceBlock (tgt x) (src x)) s s' t ∧ t ≤ τ ∧
        (∀ z, z ∉ ({tgt x} : Finset C) → s' z = s z) ∧
        ∀ z ∈ ({tgt x} : Finset C), s' z = sourceValue s (src x) := by
    intro x hx s
    obtain ⟨s', t, run, ht, keep, val⟩ := sourceBlock_run (tgt x) (src x)
      (fun d hd => far x hx d hd x hx) s
    refine ⟨s', t, run, ht.trans (hτ x hx), fun z hz => keep z fun hc => ?_, fun z hz => ?_⟩
    · exact hz (Finset.mem_singleton.mpr hc)
    · rw [Finset.mem_singleton.mp hz]
      exact val
  have gc : ∀ x ∈ l, ∀ s t : Store C,
      (∀ z, (∀ y ∈ l, z ∉ ({tgt y} : Finset C)) → s z = t z) →
      ∀ z : C, sourceValue s (src x) = sourceValue t (src x) := by
    intro x hx s t same _
    cases hx' : src x with
    | inl v => rfl
    | inr l =>
        show l.any s = l.any t
        exact any_eq_of fun d hd => same d fun y hy hm =>
          far x hx d (by rw [hx']; exact hd) y hy (Finset.mem_singleton.mp hm)
  have ap : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ ({tgt x} : Finset C),
      z ∉ ({tgt y} : Finset C) :=
    fun x _ y _ ne z hz hz' =>
      ne (inj x y ((Finset.mem_singleton.mp hz).symm.trans (Finset.mem_singleton.mp hz')))
  obtain ⟨s', t, run, ht, keep, val⟩ := each_blocks l (fun x => sourceBlock (tgt x) (src x))
    (fun x => {tgt x}) τ (fun x s _ => sourceValue s (src x)) nd h gc ap s
  refine ⟨s', t, run, ht, fun x hx => val x hx _ (Finset.mem_singleton_self _), fun z hz => ?_⟩
  exact keep z fun y hy hm => hz y hy (Finset.mem_singleton.mp hm).symm

omit [DecidableEq C] in
lemma uses_listBlock {Q : C → Prop} {c : C} {l : List C} (hc : Q c)
    (hs : ∀ d ∈ l, Q d) : (listBlock c l).Uses Q := by
  cases l with
  | nil => simpa [listBlock, put, Cmd.Uses] using hc
  | cons d l =>
      cases l with
      | nil => simp [listBlock, copy, Cmd.Uses, hs d (by simp), hc]
      | cons e l =>
          simp only [listBlock, orInto, put, Cmd.Uses, uses_each]
          exact ⟨⟨hc, hc, hc⟩, fun d hd => ⟨hc, hs d hd, hc⟩⟩

omit [DecidableEq C] in
lemma uses_sourceBlock {Q : C → Prop} {c : C} {x : Sources C} (hc : Q c)
    (hs : ∀ d ∈ sourceCells x, Q d) : (sourceBlock c x).Uses Q := by
  cases x with
  | inl v => simpa [sourceBlock, put, Cmd.Uses] using hc
  | inr l => exact uses_listBlock hc hs

omit [DecidableEq C] in
/-- A list of written cells mentions its cells and their sources. -/
lemma writeFrom_uses (l : List γ) (tgt : γ → C) (src : γ → Sources C) {Q : C → Prop}
    (ht : ∀ x ∈ l, Q (tgt x)) (hs : ∀ x ∈ l, ∀ d ∈ sourceCells (src x), Q d) :
    (writeFrom l tgt src).Uses Q :=
  uses_each.mpr fun x hx => uses_sourceBlock (ht x hx) fun d hd => hs x hx d hd

omit [DecidableEq C] in
lemma size_listBlock (c : C) (l : List C) : (listBlock c l).size ≤ 2 * listTime l + 1 := by
  cases l with
  | nil => simp [listBlock, put, Cmd.size, listTime]
  | cons d l =>
      cases l with
      | nil => simp [listBlock, copy, Cmd.size, listTime]
      | cons e l =>
          simp only [listBlock, orInto, put, Cmd.size, size_each_gate, List.length_cons, listTime]
          omega

omit [DecidableEq C] in
lemma size_sourceBlock (c : C) (x : Sources C) : (sourceBlock c x).size ≤ 2 * sourceTime x + 1 := by
  cases x with
  | inl v => simp [sourceBlock, put, Cmd.size, sourceTime]
  | inr l => exact size_listBlock c l

omit [DecidableEq C] in
/-- The code of a list of written cells: per cell twice the widest source's
time, plus two. -/
lemma writeFrom_size (l : List γ) (tgt : γ → C) (src : γ → Sources C) (τ : ℕ)
    (hτ : ∀ x ∈ l, sourceTime (src x) ≤ τ) :
    (writeFrom l tgt src).size ≤ l.length * (2 * τ + 2) + 1 := by
  have h := size_each l (fun x => sourceBlock (tgt x) (src x)) (k := 2 * τ + 1)
    (fun x hx => (size_sourceBlock _ _).trans (by have := hτ x hx; omega))
  exact h

end

end ATSPCore.Cells

namespace ATSPCore.Build
open Circuit ATSPCore.Meter
open ATSPCore.Cells

section Pins
variable {C : Type} {I O : Type} [DecidableEq I] {k q w : ℕ}

/-- The source of one cell of a pin. Its two tags and its register bits are
constants of the pin. A bit of the number of its input is read from the number
cell of that input and bit. -/
def pinCell (num : I → Fin q → C) (p : Pin I) : PinCells q w → Sources C
  | .inl false => .inl (isLow p)
  | .inl true => .inl (isInput p)
  | .inr (.inl b) => match p with | .input i => .inr [num i b] | _ => .inl false
  | .inr (.inr b) => .inl (match p with | .localBit j => bit b.val j | _ => false)

omit [DecidableEq I] in
/-- Each bit of a pin costs one gate. -/
lemma pinCell_time (num : I → Fin q → C) (p : Pin I) (x : PinCells q w) :
    sourceTime (pinCell num p x) = 1 := by
  rcases x with (v | b | b)
  · cases v <;> rfl
  · cases p <;> rfl
  · cases p <;> rfl

omit [DecidableEq I] in
/-- A cell a pin reads is the number cell of its input. -/
lemma pinCell_cells {num : I → Fin q → C} {p : Pin I} {x : PinCells q w} {d : C}
    (h : d ∈ sourceCells (pinCell num p x)) : ∃ i b, p = Pin.input i ∧ d = num i b := by
  rcases x with (v | b | b)
  · cases v <;> cases p <;> simp [pinCell, sourceCells] at h
  · cases p with
    | input i =>
        simp only [pinCell, sourceCells, List.mem_singleton] at h
        exact ⟨i, b, rfl, h⟩
    | _ => simp [pinCell, sourceCells] at h
  · cases p <;> simp [pinCell, sourceCells] at h

/-- A pin is written with its blueprint bits when the number cells hold the
bits of the numbers of the inputs. -/
lemma pinCell_bits (enc : I → ℕ) (num : I → Fin q → C) (s : Store C)
    (hnum : ∀ i b, s (num i b) = bit b.val (enc i)) (p : Pin I) (x : PinCells q w) :
    sourceValue s (pinCell num p x) = pinBits q w enc p x := by
  rcases x with (v | b | b)
  · cases v <;> cases p <;> simp [pinCell, sourceValue, pinBits]
  · cases p with
    | input i => simp [pinCell, sourceValue, pinBits, hnum]
    | _ => simp [pinCell, sourceValue, pinBits]
  · cases p <;> simp [pinCell, sourceValue, pinBits]

/-- Write the pin `p` on the cells `pc` of one pin: one gate per bit. -/
def putPin (num : I → Fin q → C) (pc : PinCells q w → C) (p : Pin I) : Cmd C :=
  writeFrom (Emit.Enum.items (PinCells q w)) pc (pinCell num p)

omit [DecidableEq I] in
/-- The bits of one pin: two tags and two numbers. -/
lemma count_pinCells : (Emit.Enum.items (PinCells q w)).length = 2 + q + w := by
  rw [Emit.Enum.count]
  simp only [PinCells, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  omega

/-- The pin is written in one gate per bit of a pin, touching no other cell.
The written cells hold the blueprint bits of the pin. -/
theorem putPin_run [DecidableEq C] (enc : I → ℕ) (num : I → Fin q → C) (pc : PinCells q w → C)
    (inj : ∀ x y, pc x = pc y → x = y) (far : ∀ i b x, num i b ≠ pc x) (p : Pin I) (s : Store C)
    (hnum : ∀ i b, s (num i b) = bit b.val (enc i)) :
    ∃ s' t, Runs (putPin num pc p) s s' t ∧ t ≤ 2 + q + w ∧
      (∀ x, s' (pc x) = pinBits q w enc p x) ∧
      ∀ z, (∀ x, pc x ≠ z) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    writeFrom_run _ pc (pinCell num p) (Emit.Enum.nodup) inj
      (fun x _ d hd y _ => by
        obtain ⟨i, b, _, rfl⟩ := pinCell_cells hd
        exact far i b y)
      1 (fun x _ => (pinCell_time num p x).le) s
  refine ⟨s', t, run, ht.trans ?_,
    fun x => (val x (Emit.Enum.full x)).trans (pinCell_bits enc num s hnum p x),
    fun z hz => keep z fun x _ => hz x⟩
  rw [count_pinCells]
  simp

/-- The source of one cell of an instruction slot: the presence and the four
table bits of the instruction, or of an empty slot, and the pins. -/
def slotCell (num : I → Fin q → C) (r : Option (Instruction I)) : SlotCells q w → Sources C
  | .inl _ => .inl r.isSome
  | .inr (.inl (u, v)) => .inl (match r with | some r => r.table u v | none => false)
  | .inr (.inr (.inl x)) => pinCell num (r.elim Pin.low (fun r => r.a)) x
  | .inr (.inr (.inr x)) => pinCell num (r.elim Pin.low (fun r => r.b)) x

omit [DecidableEq I] in
/-- Each bit of a slot costs one gate. -/
lemma slotCell_time (num : I → Fin q → C) (r : Option (Instruction I)) (x : SlotCells q w) :
    sourceTime (slotCell num r x) = 1 := by
  rcases x with (u | t | y | y)
  · cases u
    rfl
  · cases t
    rfl
  · exact pinCell_time num _ y
  · exact pinCell_time num _ y

omit [DecidableEq I] in
/-- A cell a slot reads is the number cell of an input of one of its pins. -/
lemma slotCell_cells {num : I → Fin q → C} {r : Option (Instruction I)} {x : SlotCells q w}
    {d : C} (h : d ∈ sourceCells (slotCell num r x)) : ∃ i b, d = num i b := by
  rcases x with (u | t | y | y)
  · cases u
    cases r <;> simp [slotCell, sourceCells] at h
  · obtain ⟨u, v⟩ := t
    cases r <;> simp [slotCell, sourceCells] at h
  · obtain ⟨i, b, _, e⟩ := pinCell_cells (p := r.elim Pin.low (fun r => r.a)) h
    exact ⟨i, b, e⟩
  · obtain ⟨i, b, _, e⟩ := pinCell_cells (p := r.elim Pin.low (fun r => r.b)) h
    exact ⟨i, b, e⟩

/-- A slot is written with its blueprint bits when the number cells hold the
bits of the numbers of the inputs. -/
lemma slotCell_bits (enc : I → ℕ) (num : I → Fin q → C) (s : Store C)
    (hnum : ∀ i b, s (num i b) = bit b.val (enc i)) (r : Option (Instruction I))
    (x : SlotCells q w) : sourceValue s (slotCell num r x) = slotBits q w enc r x := by
  rcases x with (u | t | y | y)
  · cases u
    cases r <;> simp [slotCell, sourceValue, slotBits]
  · obtain ⟨u, v⟩ := t
    cases r <;> simp [slotCell, sourceValue, slotBits]
  · cases r with
    | none => exact pinCell_bits enc num s hnum Pin.low y
    | some r => exact pinCell_bits enc num s hnum r.a y
  · cases r with
    | none => exact pinCell_bits enc num s hnum Pin.low y
    | some r => exact pinCell_bits enc num s hnum r.b y

/-- Write the instruction `r`, or an empty slot, on the cells `sc` of one
slot: one gate per bit. -/
def putSlot (num : I → Fin q → C) (sc : SlotCells q w → C) (r : Option (Instruction I)) :
    Cmd C := writeFrom (Emit.Enum.items (SlotCells q w)) sc (slotCell num r)

omit [DecidableEq I] in
/-- The bits of one slot: presence, four table bits and two pins. -/
lemma count_slotCells : (Emit.Enum.items (SlotCells q w)).length = 9 + 2 * q + 2 * w := by
  rw [Emit.Enum.count]
  simp only [SlotCells, PinCells, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_unit, Fintype.card_fin]
  omega

/-- The slot is written in one gate per bit of a slot, touching no other cell.
The written cells hold the blueprint bits of the slot. -/
theorem putSlot_run [DecidableEq C] (enc : I → ℕ) (num : I → Fin q → C) (sc : SlotCells q w → C)
    (inj : ∀ x y, sc x = sc y → x = y) (far : ∀ i b x, num i b ≠ sc x)
    (r : Option (Instruction I)) (s : Store C) (hnum : ∀ i b, s (num i b) = bit b.val (enc i)) :
    ∃ s' t, Runs (putSlot num sc r) s s' t ∧ t ≤ 9 + 2 * q + 2 * w ∧
      (∀ x, s' (sc x) = slotBits q w enc r x) ∧
      ∀ z, (∀ x, sc x ≠ z) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    writeFrom_run _ sc (slotCell num r) (Emit.Enum.nodup) inj
      (fun x _ d hd y _ => by
        obtain ⟨i, b, rfl⟩ := slotCell_cells hd
        exact far i b y)
      1 (fun x _ => (slotCell_time num r x).le) s
  refine ⟨s', t, run, ht.trans ?_,
    fun x => (val x (Emit.Enum.full x)).trans (slotCell_bits enc num s hnum r x),
    fun z hz => keep z fun x _ => hz x⟩
  rw [count_slotCells]
  simp

end Pins

section Nets
variable {C : Type} {I O : Type} [DecidableEq I] [DecidableEq O]

/-- The source of one cell of the blueprint of a net: the slots of its
instructions, in the order of their indices, and the pins of its outputs. -/
def netCell (c : Net I O) (k q w : ℕ) (num : I → Fin q → C) : Bp O k q w → Sources C
  | .inl (j, x) => slotCell num (c.ops[j.val]?) x
  | .inr (o, x) => pinCell num (c.read o) x

omit [DecidableEq I] [DecidableEq O] in
/-- Each bit of a blueprint costs one gate. -/
lemma netCell_time (c : Net I O) (k q w : ℕ) (num : I → Fin q → C) (x : Bp O k q w) :
    sourceTime (netCell c k q w num x) = 1 := by
  rcases x with (⟨j, y⟩ | ⟨o, y⟩)
  · exact slotCell_time num _ y
  · exact pinCell_time num _ y

omit [DecidableEq I] [DecidableEq O] in
/-- A cell the blueprint of a net reads is the number cell of an input. -/
lemma netCell_cells {c : Net I O} {k q w : ℕ} {num : I → Fin q → C} {x : Bp O k q w} {d : C}
    (h : d ∈ sourceCells (netCell c k q w num x)) : ∃ i b, d = num i b := by
  rcases x with (⟨j, y⟩ | ⟨o, y⟩)
  · exact slotCell_cells h
  · obtain ⟨i, b, _, e⟩ := pinCell_cells (p := c.read o) h
    exact ⟨i, b, e⟩

omit [DecidableEq O] in
/-- The blueprint of a net is written when the number cells hold the bits of
the numbers of the inputs. -/
lemma netCell_bits (c : Net I O) (k q w : ℕ) (enc : I → ℕ) (num : I → Fin q → C) (s : Store C)
    (hnum : ∀ i b, s (num i b) = bit b.val (enc i)) (x : Bp O k q w) :
    sourceValue s (netCell c k q w num x) = blueprint enc c k q w x := by
  rcases x with (⟨j, y⟩ | ⟨o, y⟩)
  · exact slotCell_bits enc num s hnum _ y
  · exact pinCell_bits enc num s hnum (c.read o) y

omit [DecidableEq I] [DecidableEq O] in
/-- The cells of the blueprint: per instruction slot nine cells and the two
numbers of its pins, per output the two tags and the number of its pin. -/
lemma count_bp (O : Type) [Fintype O] [Emit.Enum O] (k q w : ℕ) :
    (Emit.Enum.items (Bp O k q w)).length =
      k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w) := by
  rw [Emit.Enum.count]
  simp only [Bp, SlotCells, PinCells, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_unit, Fintype.card_fin]
  ring

omit [DecidableEq I] [DecidableEq O] in
/-- The code of the emitter on given cells: one block per bit of the image. -/
lemma emitCmd_size [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O] (q : ℕ)
    (bpc : Bp O k q w → C) (clc : Code I O k → C) (enc : I → ℕ) :
    (emitCmd q w bpc clc enc).size ≤
      netSize (Fintype.card I) (Fintype.card O) k * (max (2 * w + 7) (2 * q + 5) + 1) + 1 := by
  unfold emitCmd
  have h := size_each (Emit.Enum.items (Atom I O k)) (atomCmd q w bpc clc enc)
    (k := max (2 * w + 7) (2 * q + 5)) fun a _ => size_atomCmd q w bpc clc enc a
  rw [Emit.Enum.count, atom_count] at h
  exact h

/-- Write the blueprint of the net `c` on the cells `bpc`: one gate per bit,
reading the numbers of the inputs from the number cells. -/
def writeNet [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O] (c : Net I O) (k q w : ℕ)
    (num : I → Fin q → C) (bpc : Bp O k q w → C) : Cmd C :=
  writeFrom (Emit.Enum.items (Bp O k q w)) bpc (netCell c k q w num)

omit [DecidableEq I] [DecidableEq O] in
/-- The cells the writer of a blueprint mentions: the blueprint cells and the
number cells. -/
lemma writeNet_uses [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]
    (c : Net I O) (k q w : ℕ) (num : I → Fin q → C) (bpc : Bp O k q w → C) {Q : C → Prop}
    (hb : ∀ x, Q (bpc x)) (hn : ∀ i b, Q (num i b)) : (writeNet c k q w num bpc).Uses Q :=
  writeFrom_uses _ _ _ (fun x _ => hb x) fun x _ d hd => by
    obtain ⟨i, b, rfl⟩ := netCell_cells hd
    exact hn i b

omit [DecidableEq I] [DecidableEq O] in
/-- The code of the writer of a blueprint: four times the bits of the
blueprint, plus one. -/
lemma writeNet_size [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O] (c : Net I O) (k q w : ℕ)
    (num : I → Fin q → C) (bpc : Bp O k q w → C) :
    (writeNet c k q w num bpc).size ≤
      (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w)) * 4 + 1 := by
  have h := writeFrom_size (Emit.Enum.items (Bp O k q w)) bpc (netCell c k q w num) 1
    (fun x _ => (netCell_time c k q w num x).le)
  rw [count_bp] at h
  exact h.trans (by omega)

/-- The blueprint of a net is written in one gate per bit of the blueprint,
touching no other cell, when the number cells hold the bits of the numbers of
the inputs. -/
theorem writeNet_run [DecidableEq C] [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]
    (c : Net I O) (k q w : ℕ) (enc : I → ℕ) (num : I → Fin q → C) (bpc : Bp O k q w → C)
    (inj : ∀ x y, bpc x = bpc y → x = y) (far : ∀ i b x, num i b ≠ bpc x) (s : Store C)
    (hnum : ∀ i b, s (num i b) = bit b.val (enc i)) :
    ∃ s' t, Runs (writeNet c k q w num bpc) s s' t ∧
      t ≤ k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w) ∧
      (∀ x, s' (bpc x) = blueprint enc c k q w x) ∧
      ∀ z, (∀ x, bpc x ≠ z) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    writeFrom_run _ bpc (netCell c k q w num) (Emit.Enum.nodup) inj
      (fun x _ d hd y _ => by
        obtain ⟨i, b, rfl⟩ := netCell_cells hd
        exact far i b y)
      1 (fun x _ => (netCell_time c k q w num x).le) s
  refine ⟨s', t, run, ht.trans ?_,
    fun x => (val x (Emit.Enum.full x)).trans (netCell_bits c k q w enc num s hnum x),
    fun z hz => keep z fun x _ => hz x⟩
  rw [count_bp]
  simp

end Nets

end ATSPCore.Build
