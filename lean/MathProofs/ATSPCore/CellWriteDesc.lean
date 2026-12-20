import MathProofs.ATSPCore.CellWritePrograms

/-! Writing a blueprint from a description on cells. The *description* of a
program holds, for every pin, its two tags and the bits of its register
offset, and one cell per input that is set exactly for the pin's input; for
every slot, its presence and its four table bits. It differs from the
blueprint in that the description names an input by its identity and the
blueprint by its number under an order. The *generic writer* `writeDesc` is
fixed by the two types, the instruction bound, the two widths and the input
order alone: it copies every tag, table bit and register bit, and takes for
each bit of the number of an input the disjunction of the input cells of the
inputs whose number has that bit, which is the port enumeration. From any
store holding the description of a program it writes the blueprint in at most
three more steps per bit than there are inputs, touching no other cell. The
generic assembler then runs the emitter. So the construction of a program is
charged from its description; producing the description of a generated program
from its dimensions, the gate constructions, is not charged. -/
namespace ATSPCore.Build
open Circuit ATSPCore.Meter
open ATSPCore.Cells

section Pins
variable {C : Type} {I O : Type} [DecidableEq I] {k q w : ℕ}

/-- The description of a pin: its two tags, one cell per input and the bits
of its register offset. -/
abbrev PinDesc (I : Type) (w : ℕ) := Bool ⊕ (I ⊕ Fin w)

/-- The description of an instruction slot: its presence, four table bits and
two pins. -/
abbrev SlotDesc (I : Type) (w : ℕ) := Unit ⊕ (Bool × Bool) ⊕ PinDesc I w ⊕ PinDesc I w

/-- The description of a program with at most `k` instructions: one slot per
instruction and one pin per output. -/
abbrev Desc (O I : Type) (k w : ℕ) := Fin k × SlotDesc I w ⊕ O × PinDesc I w

/-- The equality decisions of the description cells, named once. -/
instance (w : ℕ) : DecidableEq (PinDesc I w) := by infer_instance

instance (w : ℕ) : DecidableEq (SlotDesc I w) := by infer_instance

instance [DecidableEq O] (k w : ℕ) : DecidableEq (Desc O I k w) := by infer_instance

/-- Whether a pin is a given input. -/
def inputIs (p : Pin I) (i : I) : Bool :=
  match p with | .input i' => decide (i' = i) | _ => false

/-- The description of a pin: an input is named by its one cell. -/
def pinDesc (w : ℕ) (p : Pin I) : PinDesc I w → Bool
  | .inl false => isLow p
  | .inl true => isInput p
  | .inr (.inl i) => inputIs p i
  | .inr (.inr b) => match p with | .localBit j => bit b.val j | _ => false

/-- The description of an instruction, or of an empty slot. -/
def slotDesc (w : ℕ) (r : Option (Instruction I)) : SlotDesc I w → Bool
  | .inl _ => r.isSome
  | .inr (.inl (u, v)) => match r with | some r => r.table u v | none => false
  | .inr (.inr (.inl x)) => pinDesc w (r.elim Pin.low (fun r => r.a)) x
  | .inr (.inr (.inr x)) => pinDesc w (r.elim Pin.low (fun r => r.b)) x

/-- The description of a program: its instructions and its outputs. -/
def description (c : Net I O) (k w : ℕ) : Desc O I k w → Bool
  | .inl (j, x) => slotDesc w (c.ops[j.val]?) x
  | .inr (o, x) => pinDesc w (c.read o) x

/-- The source of one cell of a pin of the blueprint, read from the cells of
the pin's description: the tags and the register bits are copied, and a bit of
the number of the input is the disjunction of the input cells of the inputs
whose number has that bit. -/
def descCell [Fintype I] [Emit.Enum I] (enc : I → ℕ) (dc : PinDesc I w → C) :
    PinCells q w → Sources C
  | .inl false => .inr [dc (.inl false)]
  | .inl true => .inr [dc (.inl true)]
  | .inr (.inl b) =>
      .inr ((Emit.Enum.items I).filter (fun i => bit b.val (enc i)) |>.map
        (fun i => dc (.inr (.inl i))))
  | .inr (.inr b) => .inr [dc (.inr (.inr b))]

omit [DecidableEq I] in
/-- Each bit of a pin of the blueprint costs at most three steps more than
there are inputs. -/
lemma descCell_time [Fintype I] [Emit.Enum I] (enc : I → ℕ) (dc : PinDesc I w → C)
    (x : PinCells q w) : sourceTime (descCell enc dc x) ≤ Fintype.card I + 3 := by
  rcases x with (v | b | b)
  · cases v <;> simp [descCell, sourceTime, listTime]
  · refine le_trans (sourceTime_le _) ?_
    have hf := List.length_filter_le (fun i => bit b.val (enc i)) (Emit.Enum.items I)
    rw [Emit.Enum.count] at hf
    rw [descCell, sourceCells, List.length_map]
    omega
  · simp [descCell, sourceTime, listTime]

omit [DecidableEq I] in
/-- A cell the generic writer reads is a description cell of the pin. -/
lemma descCell_cells [Fintype I] [Emit.Enum I] {enc : I → ℕ} {dc : PinDesc I w → C}
    {x : PinCells q w} {d : C} (h : d ∈ sourceCells (descCell enc dc x)) :
    ∃ y : PinDesc I w, d = dc y := by
  rcases x with (v | b | b)
  · cases v <;> simp [descCell, sourceCells] at h <;> exact ⟨_, h⟩
  · simp only [descCell, sourceCells, List.mem_map] at h
    obtain ⟨i, _, e⟩ := h
    exact ⟨.inr (.inl i), e.symm⟩
  · simp [descCell, sourceCells] at h
    exact ⟨_, h⟩

/-- A pin is written with its blueprint bits when its description cells hold
its description. -/
lemma descCell_bits [Fintype I] [Emit.Enum I] (q w : ℕ) (enc : I → ℕ) (dc : PinDesc I w → C)
    (s : Store C) (p : Pin I) (hs : ∀ x, s (dc x) = pinDesc w p x) (x : PinCells q w) :
    sourceValue s (descCell enc dc x) = pinBits q w enc p x := by
  rcases x with (v | b | b)
  · cases v <;> simp [descCell, sourceValue, pinBits, pinDesc, hs]
  · simp only [descCell, sourceValue, List.any_map, Function.comp_def]
    rw [any_eq_of fun i _ => hs _, List.any_filter]
    cases hp : p with
    | low =>
        rw [List.any_eq_false.mpr fun i _ hi => by simp [pinDesc, inputIs] at hi]
        simp [pinBits]
    | localBit n =>
        rw [List.any_eq_false.mpr fun i _ hi => by simp [pinDesc, inputIs] at hi]
        simp [pinBits]
    | input i₀ =>
        by_cases hb : bit b.val (enc i₀) = true
        · rw [List.any_eq_true.mpr ⟨i₀, Emit.Enum.full i₀, by simp [pinDesc, inputIs, hb]⟩]
          simp [pinBits, hb]
        · rw [List.any_eq_false.mpr fun i _ hi => by
            have h2 := (Bool.and_eq_true_iff.mp hi).2
            have e : i₀ = i := decide_eq_true_iff.mp (by simpa [pinDesc, inputIs] using h2)
            subst e
            exact hb (Bool.and_eq_true_iff.mp hi).1]
          simp [pinBits, hb]
  · cases p <;> simp [descCell, sourceValue, pinBits, pinDesc, hs]

/-- The source of one cell of a slot of the blueprint, read from the cells of
the slot's description. -/
def slotDescCell [Fintype I] [Emit.Enum I] (enc : I → ℕ) (dc : SlotDesc I w → C) :
    SlotCells q w → Sources C
  | .inl _ => .inr [dc (.inl ())]
  | .inr (.inl (u, v)) => .inr [dc (.inr (.inl (u, v)))]
  | .inr (.inr (.inl x)) => descCell enc (fun y => dc (.inr (.inr (.inl y)))) x
  | .inr (.inr (.inr x)) => descCell enc (fun y => dc (.inr (.inr (.inr y)))) x

omit [DecidableEq I] in
/-- Each bit of a slot of the blueprint costs at most three steps more than
there are inputs. -/
lemma slotDescCell_time [Fintype I] [Emit.Enum I] (enc : I → ℕ) (dc : SlotDesc I w → C)
    (x : SlotCells q w) : sourceTime (slotDescCell enc dc x) ≤ Fintype.card I + 3 := by
  rcases x with (u | t | y | y)
  · simp [slotDescCell, sourceTime, listTime]
  · simp [slotDescCell, sourceTime, listTime]
  · simp only [slotDescCell]
    exact descCell_time enc _ y
  · simp only [slotDescCell]
    exact descCell_time enc _ y

omit [DecidableEq I] in
/-- A cell the generic writer reads is a description cell of the slot. -/
lemma slotDescCell_cells [Fintype I] [Emit.Enum I] {enc : I → ℕ} {dc : SlotDesc I w → C}
    {x : SlotCells q w} {d : C} (h : d ∈ sourceCells (slotDescCell enc dc x)) :
    ∃ y : SlotDesc I w, d = dc y := by
  rcases x with (u | t | y | y)
  · simp [slotDescCell, sourceCells] at h
    exact ⟨.inl (), h⟩
  · simp [slotDescCell, sourceCells] at h
    exact ⟨.inr (.inl t), h⟩
  · rw [slotDescCell] at h
    obtain ⟨z, e⟩ := descCell_cells h
    exact ⟨.inr (.inr (.inl z)), e⟩
  · rw [slotDescCell] at h
    obtain ⟨z, e⟩ := descCell_cells h
    exact ⟨.inr (.inr (.inr z)), e⟩

/-- A slot is written with its blueprint bits when its description cells hold
its description. -/
lemma slotDescCell_bits [Fintype I] [Emit.Enum I] (q w : ℕ) (enc : I → ℕ) (dc : SlotDesc I w → C)
    (s : Store C) (r : Option (Instruction I)) (hs : ∀ x, s (dc x) = slotDesc w r x)
    (x : SlotCells q w) : sourceValue s (slotDescCell enc dc x) = slotBits q w enc r x := by
  rcases x with (u | t | y | y)
  · cases u
    cases r <;> simp [slotDescCell, sourceValue, slotBits, slotDesc, hs]
  · cases t
    cases r <;> simp [slotDescCell, sourceValue, slotBits, slotDesc, hs]
  · cases r with
    | none => exact descCell_bits q w enc _ s _ (fun z => (hs (.inr (.inr (.inl z)))).trans rfl) y
    | some r =>
        exact descCell_bits q w enc _ s _ (fun z => (hs (.inr (.inr (.inl z)))).trans rfl) y
  · cases r with
    | none => exact descCell_bits q w enc _ s _ (fun z => (hs (.inr (.inr (.inr z)))).trans rfl) y
    | some r =>
        exact descCell_bits q w enc _ s _ (fun z => (hs (.inr (.inr (.inr z)))).trans rfl) y

end Pins

section Nets
variable {C : Type} {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Emit.Enum I]
  [Fintype O] [Emit.Enum O] {k q w : ℕ}

/-- The source of one cell of the blueprint of a program, read from the cells
of its description. -/
def descSource (enc : I → ℕ) (k q w : ℕ) (dc : Desc O I k w → C) : Bp O k q w → Sources C
  | .inl (j, x) => slotDescCell enc (fun y => dc (.inl (j, y))) x
  | .inr (o, x) => descCell enc (fun y => dc (.inr (o, y))) x

omit [DecidableEq I] [DecidableEq O] [Fintype O] [Emit.Enum O] in
/-- Each bit of the blueprint of a program costs at most three steps more
than there are inputs. -/
lemma descSource_time (enc : I → ℕ) (k q w : ℕ) (dc : Desc O I k w → C) (x : Bp O k q w) :
    sourceTime (descSource enc k q w dc x) ≤ Fintype.card I + 3 := by
  rcases x with (⟨j, y⟩ | ⟨o, y⟩)
  · simp only [descSource]
    exact slotDescCell_time enc _ y
  · simp only [descSource]
    exact descCell_time enc _ y

omit [DecidableEq I] [DecidableEq O] [Fintype O] [Emit.Enum O] in
/-- A cell the generic writer reads is a description cell of the program. -/
lemma descSource_cells {enc : I → ℕ} {k q w : ℕ} {dc : Desc O I k w → C} {x : Bp O k q w}
    {d : C} (h : d ∈ sourceCells (descSource enc k q w dc x)) :
    ∃ y : Desc O I k w, d = dc y := by
  rcases x with (⟨j, y⟩ | ⟨o, y⟩)
  · simp only [descSource] at h
    obtain ⟨z, e⟩ := slotDescCell_cells h
    exact ⟨.inl (j, z), e⟩
  · simp only [descSource] at h
    obtain ⟨z, e⟩ := descCell_cells h
    exact ⟨.inr (o, z), e⟩

omit [DecidableEq O] [Fintype O] [Emit.Enum O] in
/-- The blueprint of a program is written when its description cells hold its
description. -/
lemma descSource_bits (c : Net I O) (k q w : ℕ) (enc : I → ℕ) (dc : Desc O I k w → C) (s : Store C)
    (hs : ∀ x, s (dc x) = description c k w x) (x : Bp O k q w) :
    sourceValue s (descSource enc k q w dc x) = blueprint enc c k q w x := by
  rcases x with (⟨j, y⟩ | ⟨o, y⟩)
  · exact slotDescCell_bits q w enc _ s _ (fun z => (hs (.inl (j, z))).trans rfl) y
  · exact descCell_bits q w enc _ s _ (fun z => (hs (.inr (o, z))).trans rfl) y

/-- The generic writer: fixed by the two types, the instruction bound, the two
widths and the input order, it writes the blueprint of whatever program its
description cells hold. -/
def writeDesc (enc : I → ℕ) (k q w : ℕ) (dc : Desc O I k w → C) (bpc : Bp O k q w → C) : Cmd C :=
  writeFrom (Emit.Enum.items (Bp O k q w)) bpc (descSource enc k q w dc)

omit [DecidableEq I] [DecidableEq O] in
/-- The generic writer mentions only the blueprint and description cells. -/
lemma writeDesc_uses [DecidableEq C] (enc : I → ℕ) (k q w : ℕ) (dc : Desc O I k w → C)
    (bpc : Bp O k q w → C) {Q : C → Prop} (hb : ∀ x, Q (bpc x)) (hd : ∀ y, Q (dc y)) :
    (writeDesc enc k q w dc bpc).Uses Q :=
  writeFrom_uses _ _ _ (fun x _ => hb x) fun x _ d hm => by
    obtain ⟨y, e⟩ := descSource_cells hm
    rw [e]
    exact hd y

omit [DecidableEq I] [DecidableEq O] in
/-- The code of the generic writer: per bit of the blueprint twice the time
of its source, plus two. -/
lemma writeDesc_size [DecidableEq C] (enc : I → ℕ) (k q w : ℕ) (dc : Desc O I k w → C)
    (bpc : Bp O k q w → C) : (writeDesc enc k q w dc bpc).size ≤
      (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w)) * (2 * (Fintype.card I + 3) + 2) + 1 := by
  have h := writeFrom_size (Emit.Enum.items (Bp O k q w)) bpc (descSource enc k q w dc)
    (Fintype.card I + 3) (fun x _ => descSource_time enc k q w dc x)
  rw [count_bp] at h
  exact h

/-- From any store whose description cells hold the description of a program,
the generic writer writes its blueprint, within three steps more per bit than
there are inputs, touching no other cell. -/
theorem writeDesc_run [DecidableEq C] (c : Net I O) (k q w : ℕ) (enc : I → ℕ)
    (dc : Desc O I k w → C) (bpc : Bp O k q w → C) (inj : ∀ x y, bpc x = bpc y → x = y)
    (far : ∀ x d, d ∈ sourceCells (descSource enc k q w dc x) → ∀ y, d ≠ bpc y) (s : Store C)
    (hs : ∀ x, s (dc x) = description c k w x) :
    ∃ s' t, Runs (writeDesc enc k q w dc bpc) s s' t ∧
      t ≤ (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w)) * (Fintype.card I + 3) ∧
      (∀ x, s' (bpc x) = blueprint enc c k q w x) ∧
      ∀ z, (∀ x, bpc x ≠ z) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    writeFrom_run _ bpc (descSource enc k q w dc) (Emit.Enum.nodup) inj
      (fun x _ d hd y _ => far x d hd y) (Fintype.card I + 3)
      (fun x _ => descSource_time enc k q w dc x) s
  refine ⟨s', t, run, ht.trans ?_,
    fun x => (val x (Emit.Enum.full x)).trans (descSource_bits c k q w enc dc s hs x),
    fun z hz => keep z fun x _ => hz x⟩
  rw [count_bp]

end Nets

section Assemble
variable {C : Type} {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Emit.Enum I]
  [Fintype O] [Emit.Enum O] {k q w : ℕ}

/-- The cells of the generic assembler on its own: the description, the
blueprint and the code. -/
abbrev DescRoom (O I : Type) (k q w : ℕ) := Desc O I k w ⊕ Bp O k q w ⊕ Code I O k

/-- The equality decision of the cells of the generic assembler, named once. -/
instance (k q w : ℕ) : DecidableEq (DescRoom O I k q w) := by infer_instance

/-- The generic assembler on its own cells: the blueprint from the
description, then the image. -/
def descAssembler (enc : I → ℕ) (k q w : ℕ) : Cmd (DescRoom O I k q w) :=
  .seq (writeDesc enc k q w (fun x => Sum.inl x) (fun x => Sum.inr (Sum.inl x)))
    (emitCmd q w (fun x => Sum.inr (Sum.inl x)) (fun y => Sum.inr (Sum.inr y)) enc)

omit [DecidableEq I] [DecidableEq O] in
/-- The time of the generic assembly: at most three steps more per bit of the
blueprint than there are inputs, and one block per bit of the image. -/
def descTime (i o k q w : ℕ) : ℕ :=
  (k * (9 + 2 * q + 2 * w) + o * (2 + q + w)) * (i + 3) + netSize i o k * max (w + 3) (q + 2)

/-- From any store holding the description of a program, the generic assembler
writes its blueprint and then its image within `descTime`, touching no other
cell. -/
theorem cell_descAssemble (c : Net I O) (k q w : ℕ) (enc : I → ℕ) (henc : ∀ i, enc i < 2 ^ q)
    (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
    (s : Store (DescRoom O I k q w))
    (hs : ∀ x, s (Sum.inl x) = description c k w x) :
    ∃ s' t, Runs (descAssembler enc k q w) s s' t ∧
      t ≤ descTime (Fintype.card I) (Fintype.card O) k q w ∧
      (∀ x, s' (Sum.inr (Sum.inl x)) = blueprint enc c k q w x) ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ z, (∀ x, z ≠ Sum.inl x) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z := by
  obtain ⟨s₂, t₂, r₂, ht₂, v₂, k₂⟩ :=
    writeDesc_run c k q w enc (fun x => (Sum.inl x : DescRoom O I k q w))
      (fun x => Sum.inr (Sum.inl x)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
      (fun x d hm y h => by
        obtain ⟨z, e⟩ := descSource_cells hm
        exact Sum.inl_ne_inr (e.symm.trans h)) s hs
  obtain ⟨s₃, t₃, r₃, ht₃, v₃, k₃⟩ :=
    emitCmd_run c k q w enc henc hinj hk hw (fun x => Sum.inr (Sum.inl x))
      (fun y => Sum.inr (Sum.inr y)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
      (fun _ _ h => Sum.inl_ne_inr (Sum.inr.inj h)) s₂ v₂
  rw [atom_count] at ht₃
  refine ⟨s₃, t₂ + t₃, r₂.seq r₃, ?_,
    fun x => (k₃ _ fun y h => Sum.inl_ne_inr (Sum.inr.inj h)).trans (v₂ x), v₃,
    fun z h1 h2 h3 => ?_⟩
  · unfold descTime
    omega
  · rw [k₃ z h3, k₂ z fun x h => h2 x h.symm]

/-- The generic assembler mentions only the description, blueprint and code
cells. -/
lemma descAssembler_cells (enc : I → ℕ) (k q w : ℕ) {Q : DescRoom O I k q w → Prop}
    (hd : ∀ x : Desc O I k w, Q (Sum.inl x))
    (hb : ∀ x : Bp O k q w, Q (Sum.inr (Sum.inl x)))
    (hc : ∀ y : Code I O k, Q (Sum.inr (Sum.inr y))) (z : DescRoom O I k q w)
    (hz : z ∈ (descAssembler enc k q w).cells) : Q z := by
  have h2 : (writeDesc enc k q w (fun x => (Sum.inl x : DescRoom O I k q w))
      (fun x => Sum.inr (Sum.inl x))).Uses Q :=
    writeDesc_uses enc k q w _ _ (fun x => hb x) (fun x => hd x)
  have h3 : (emitCmd q w (fun x : Bp O k q w => Sum.inr (Sum.inl x))
      (fun y : Code I O k => Sum.inr (Sum.inr y)) enc).Uses Q :=
    uses_each.mpr fun a _ => uses_atomCmd q w _ _ enc hb hc a
  have h : (descAssembler enc k q w).Uses Q := ⟨h2, h3⟩
  exact ((uses_cells _).mono (fun z hz => h.cells z hz)).cells z hz

end Assemble

section Described
variable [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]

/-- A program with at most `k` instructions is assembled from its description
when, from every store holding its description on the description cells, the
generic assembler, which does not depend on the program, writes its blueprint
and then its image within `descTime` and touches no other cell. -/
def Described (c : Net I O) (k : ℕ) : Prop :=
  ∀ s : Store (DescRoom O I k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
    (∀ x, s (Sum.inl x) = description c k (Nat.clog 2 k) x) →
    ∃ s' t, Runs (descAssembler index k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s s' t ∧
      t ≤ descTime (Fintype.card I) (Fintype.card O) k (Nat.clog 2 (Fintype.card I))
        (Nat.clog 2 k) ∧
      (∀ x, s' (Sum.inr (Sum.inl x)) =
        blueprint index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) x) ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ z, (∀ x, z ≠ Sum.inl x) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z

/-- Every program of at most `k` instructions is assembled from its
description by the one generic assembler within the time of the two
dimensions and `k`. -/
theorem described_of_size (c : Net I O) (k : ℕ) (hk : c.ops.length ≤ k) : Described c k :=
  fun s hs =>
    cell_descAssemble c k _ _ index (fun i => index_lt i) index_injective hk
      (Nat.le_pow_clog (by omega) k) s hs

end Described

section Bound
variable {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Emit.Enum I] [Fintype O]
  [Emit.Enum O]

omit [DecidableEq I] [DecidableEq O] in
/-- A cubic term with these coefficients is below `(M + 1)` times the fifth
power of `M` plus two. -/
lemma cube_le_pow5 (M : ℕ) : 6 * M ^ 3 + 29 * M ^ 2 + 33 * M ≤ (M + 1) * (M + 2) ^ 5 := by
  rcases Nat.lt_or_ge M 5 with h | h
  · have e : M = 0 ∨ M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 := by omega
    rcases e with h | h | h | h | h <;> subst h <;> norm_num
  · have h3 : 125 ≤ M ^ 3 := by
      have := Nat.pow_le_pow_left h 3
      norm_num at this
      exact this
    have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (n := M) (by omega) (i := 2) (j := 3) (by omega)
    have h1 : M ≤ M ^ 3 := by
      calc M = M ^ 1 := (Nat.pow_one M).symm
        _ ≤ M ^ 3 := Nat.pow_le_pow_right (n := M) (by omega) (i := 1) (j := 3) (by omega)
    have hmul : (M + 1) * (M + 2) ^ 5 ≥ M * M ^ 5 := by
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 5)
    have h5 : M ^ 6 ≤ M * M ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hexp : M ^ 3 * M ^ 3 = M ^ 6 := by rw [← Nat.pow_add]
    nlinarith

/-- The generic assembly time in closed form: the sixth power of the largest
of the two dimensions and the instruction bound, plus two. -/
lemma descTime_le (i o k : ℕ) :
    descTime i o k (Nat.clog 2 i) (Nat.clog 2 k) ≤ (max i (max o k) + 2) ^ 6 := by
  have hq : Nat.clog 2 i ≤ i := clog_le i
  have hw : Nat.clog 2 k ≤ k := clog_le k
  have hemit := emitTime_le i o k
  have hi : i ≤ max i (max o k) := by omega
  have hk : k ≤ max i (max o k) := by omega
  have ho : o ≤ max i (max o k) := by omega
  have a1 : (k * (9 + 2 * Nat.clog 2 i + 2 * Nat.clog 2 k) + o * (2 + Nat.clog 2 i + Nat.clog 2 k)) ≤
      max i (max o k) * (11 + 6 * max i (max o k)) := by
    have a2 : k * (9 + 2 * Nat.clog 2 i + 2 * Nat.clog 2 k) ≤
        max i (max o k) * (9 + 4 * max i (max o k)) := Nat.mul_le_mul hk (by omega)
    have a3 : o * (2 + Nat.clog 2 i + Nat.clog 2 k) ≤
        max i (max o k) * (2 + 2 * max i (max o k)) := Nat.mul_le_mul ho (by omega)
    nlinarith [a2, a3]
  have w1 : (k * (9 + 2 * Nat.clog 2 i + 2 * Nat.clog 2 k) + o * (2 + Nat.clog 2 i + Nat.clog 2 k)) *
      (i + 3) ≤ 6 * max i (max o k) ^ 3 + 29 * max i (max o k) ^ 2 + 33 * max i (max o k) := by
    have a4 : i + 3 ≤ max i (max o k) + 3 := by omega
    have := Nat.mul_le_mul a1 a4
    nlinarith
  have hlin := cube_le_pow5 (max i (max o k))
  have hpow : (max i (max o k) + 2) ^ 6 =
      (max i (max o k) + 2) ^ 5 * (max i (max o k) + 2) := Nat.pow_succ _ _
  have hlast : (max i (max o k) + 1) * (max i (max o k) + 2) ^ 5 + (max i (max o k) + 2) ^ 5 ≤
      (max i (max o k) + 2) ^ 5 * (max i (max o k) + 2) := by
    have := Nat.mul_le_mul_right ((max i (max o k) + 2) ^ 5)
      (show max i (max o k) + 1 ≤ max i (max o k) + 2 by omega)
    nlinarith
  unfold descTime
  calc (k * (9 + 2 * Nat.clog 2 i + 2 * Nat.clog 2 k) + o * (2 + Nat.clog 2 i + Nat.clog 2 k)) *
        (i + 3) + netSize i o k * max (Nat.clog 2 k + 3) (Nat.clog 2 i + 2)
      ≤ 6 * max i (max o k) ^ 3 + 29 * max i (max o k) ^ 2 + 33 * max i (max o k) + emitTime i o k :=
        Nat.add_le_add_right w1 _
    _ ≤ (max i (max o k) + 1) * (max i (max o k) + 2) ^ 5 + (max i (max o k) + 2) ^ 5 :=
        Nat.add_le_add hlin hemit
    _ ≤ (max i (max o k) + 2) ^ 5 * (max i (max o k) + 2) := hlast
    _ = (max i (max o k) + 2) ^ 6 := hpow.symm

/-- The generic assembly time in closed form: the sixth power of the largest
of the two dimensions and the instruction bound, plus two. -/
theorem Described.sixth {c : Net I O} {k : ℕ} (h : Described c k)
    (s : Store (DescRoom O I k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
    (hs : ∀ x, s (Sum.inl x) = description c k (Nat.clog 2 k) x) :
    ∃ s' t, Runs (descAssembler index k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s s' t ∧
      t ≤ (max (Fintype.card I) (max (Fintype.card O) k) + 2) ^ 6 ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ z, (∀ x, z ≠ Sum.inl x) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z := by
  obtain ⟨s', t, run, ht, bp, img, keep⟩ := h s hs
  exact ⟨s', t, run, ht.trans (descTime_le _ _ _), img, keep⟩

/-- An assembled description determines the program: no other program of at
most `k` instructions has that image. -/
theorem Described.unique {c : Net I O} {k : ℕ} (hk : c.ops.length ≤ k)
    (s : Store (DescRoom O I k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
    (hs : ∀ x, s (Sum.inl x) = description c k (Nat.clog 2 k) x) :
    ∃ s' : Store (DescRoom O I k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ d : Net I O, d.ops.length ≤ k → image k d = (fun y => s' (Sum.inr (Sum.inr y))) → d = c := by
  obtain ⟨s', t, run, ht, bp, img, keep⟩ := described_of_size c k hk s hs
  refine ⟨s', img, fun d hd hval => ?_⟩
  refine image_unique hd hk (funext fun y => ?_)
  rw [show image k d y = s' (Sum.inr (Sum.inr y)) from congrFun hval y]
  exact img y

end Bound

end ATSPCore.Build
