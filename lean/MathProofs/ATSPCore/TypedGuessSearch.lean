import MathProofs.ATSPCore.TypedGuessRecognition
import MathProofs.ATSPCore.CellEnumerate
import MathProofs.ATSPCore.CellRename

/-! The guess search on cells. One enumeration level per component of the guess:
the anchor column outermost, then the second label, then one level per type,
the search for the guess on the cells innermost. The levels enumerate the guess
space as a mixed-radix product with code and cells linear in each factor. The
search stops with the hit cell and the found core on the search's result cells,
or after every guess has been rejected. The command agrees with the abstract
guess search of `Typed`. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit Emit
open scoped Classical

/-- The scratch cells of the guess search besides those of the deletion search:
one enumeration level per component of the guess, and the hit cell. -/
inductive Aux (V : Type)
  | waitAnchor (v : V)
  | seenAnchor
  | goAnchor
  | waitSecond (v : V)
  | seenSecond
  | goSecond
  | waitReps (i : ℕ) (t : Option (V × V))
  | seenReps (i : ℕ)
  | goReps (i : ℕ)
  | hit

variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] (b a : ℕ)

/-- The store of the guess search: the cells of the deletion search for a
guess, and the scratch. -/
abbrev GCell (V I : Type) (b a : ℕ) := Slot (Address V I b ⊕ GuessSlot V a) V ⊕ Aux V

set_option synthInstance.maxSize 256

local notation "n₀" => Fintype.card V

/-- The anchor cells of the guess: the cursor of the anchor level. -/
def anchorCell (v : V) : GCell V I b a := .inl (.input (.inr (GuessSlot.anchor v)))

/-- The second-label cells of the guess: the cursor of the second level. -/
def secondCell (v : V) : GCell V I b a := .inl (.input (.inr (GuessSlot.second v)))

/-- The representative cells of type `i`: the cursor of the level of that type. -/
def repCell (i : ℕ) (t : Option (V × V)) : GCell V I b a := .inl (.input (.inr (GuessSlot.reps i t)))

/-- The hit cell. -/
def hitCell : GCell V I b a := .inr .hit

/-- The anchor level. -/
def anchorLevel : Level (GCell V I b a) V :=
  ⟨fun v => .inr (.waitAnchor v), anchorCell V I b a, .inr .seenAnchor, .inr .goAnchor⟩

/-- The second-label level. -/
def secondLevel : Level (GCell V I b a) V :=
  ⟨fun v => .inr (.waitSecond v), secondCell V I b a, .inr .seenSecond, .inr .goSecond⟩

/-- The level of the representatives of type `i`. -/
def repsLevel (i : ℕ) : Level (GCell V I b a) (Option (V × V)) :=
  ⟨fun t => .inr (.waitReps i t), repCell V I b a i, .inr (.seenReps i), .inr (.goReps i)⟩

/-- The deletion search for the guess on the cells; a found core raises the hit cell. -/
def searchAt (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) (o : Emit.Order V) (m : ℕ) : Cmd (GCell V I b a) :=
  .seq ((searchCmd o (guessNet V I b a) (min m (Fintype.card V))).rename Sum.inl)
    (.gate (· || ·) (hitCell V I b a) (.inl .found) (hitCell V I b a))

/-- The levels of the types below `k`, the highest outermost, around the search. -/
def typeLevels (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) (o : Emit.Order V) (m : ℕ) : ℕ → Cmd (GCell V I b a)
  | 0 => searchAt V I b a o m
  | k+1 => Level.run (repsLevel V I b a k) (Fintype.card (Option (V × V)))
      (Enum.items (Option (V × V))) (.inr .hit) (typeLevels V I b a o m k)

/-- The guess search: the anchor column outermost, then the second label, then the types. -/
def guessCmd (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) (o : Emit.Order V) (m : ℕ) : Cmd (GCell V I b a) :=
  Level.run (anchorLevel V I b a) (Fintype.card V) (Enum.items V) (.inr .hit)
    (Level.run (secondLevel V I b a) (Fintype.card V) (Enum.items V) (.inr .hit)
      (typeLevels V I b a o m a))

/-- The steps of the search body: the search, its initialization and the hit gate. -/
def searchTime (n a b m : ℕ) : ℕ :=
  (7*n+7) * time n (gOracleCost n (guessCost n a b)) (a-1) (min m n) + n + 3

/-- The steps of one level over `r` elements around a body of at most `t` steps. -/
def levelTime (r t : ℕ) : ℕ := (r+1) * (t + 5*r + 5) + 2*r + 3

/-- The steps of the levels of the types below `k`. -/
def typesTime (n a b m : ℕ) : ℕ → ℕ
  | 0 => searchTime n a b m
  | k+1 => levelTime (n*n+1) (typesTime n a b m k)

/-- The steps of the guess search. -/
def guessTime (n a b m : ℕ) : ℕ := levelTime n (levelTime n (typesTime n a b m a))

/-- The code of the search body. -/
def searchCode (n g : ℕ) : ℕ := (n+1) * (2*g + 24*n + 43) + 2*n + 6

/-- The code of the levels of the types below `k`. -/
def typesCode (n g : ℕ) : ℕ → ℕ
  | 0 => searchCode n g
  | k+1 => typesCode n g k + 12*(n*n+1) + 23

/-- The code of the guess search. -/
def guessCode (n g a : ℕ) : ℕ := typesCode n g a + 24*n + 46

section Writes

variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] {b a : ℕ}

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells that the levels of the types below `k` and their search may write: the
search's own cells, the scratch of those levels, the representative cells of the types
below `k`, and the hit cell. Never the zero cell, the data, the anchor or the second
label. -/
def Written (V I : Type) (b a k : ℕ) : GCell V I b a → Prop
  | .inl .zero => False
  | .inl (.input (.inl _)) => False
  | .inl (.input (.inr (.anchor _))) => False
  | .inl (.input (.inr (.second _))) => False
  | .inl (.input (.inr (.reps i _))) => i < k
  | .inl _ => True
  | .inr (.waitReps i _) => i < k
  | .inr (.seenReps i) => i < k
  | .inr (.goReps i) => i < k
  | .inr .hit => True
  | _ => False

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
lemma Written.mono {k k' : ℕ} (h : k ≤ k') : ∀ z, Written V I b a k z → Written V I b a k' z := by
  intro z hz
  cases z with
  | inl z' =>
    cases z' with
    | zero => exact hz
    | input i =>
      cases i with
      | inl i' => exact hz
      | inr g =>
        cases g with
        | anchor v => exact hz
        | second v => exact hz
        | reps i t => exact Nat.lt_of_lt_of_le hz h
    | tape t => exact hz
    | found => exact hz
    | result v => exact hz
    | mask j v => exact hz
    | out j v => exact hz
    | wait j v => exact hz
    | cur j v => exact hz
    | both j v => exact hz
    | bad j => exact hz
    | seen j => exact hz
    | hit j => exact hz
    | go j => exact hz
  | inr z' =>
    cases z' with
    | waitAnchor v => exact hz
    | seenAnchor => exact hz
    | goAnchor => exact hz
    | waitSecond v => exact hz
    | seenSecond => exact hz
    | goSecond => exact hz
    | waitReps i t => exact Nat.lt_of_lt_of_le hz h
    | seenReps i => exact Nat.lt_of_lt_of_le hz h
    | goReps i => exact Nat.lt_of_lt_of_le hz h
    | hit => exact hz

omit [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The deletion search writes only its own registers, flags, result and frames. -/
lemma searchInto (o : Emit.Order V) (c : Net ((Address V I b ⊕ GuessSlot V a) ⊕ V) V) (d : ℕ) :
    (searchCmd o c d).Into (Scratch (d+1)) := by
  have h := (level_into o c d).mono fun _ => scratch_succ
  simp [searchCmd, Cmd.Into, Scratch, h]

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A search cell is a written cell. -/
lemma search_written (k d : ℕ) : ∀ z' : Slot (Address V I b ⊕ GuessSlot V a) V,
    Scratch d z' → Written V I b a k (.inl z')
  | .zero, h => by simp [Scratch] at h
  | .input i, h => by simp [Scratch] at h
  | .tape t, _ => trivial
  | .found, _ => trivial
  | .result v, _ => trivial
  | .mask j v, _ => trivial
  | .out j v, _ => trivial
  | .wait j v, _ => trivial
  | .cur j v, _ => trivial
  | .both j v, _ => trivial
  | .bad j, _ => trivial
  | .seen j, _ => trivial
  | .hit j, _ => trivial
  | .go j, _ => trivial

/-- The search body writes only search cells and the hit cell. -/
lemma searchAt_writes (o : Emit.Order V) (m : ℕ) :
    ∀ z ∈ (searchAt V I b a o m).writes, Written V I b a 0 z := by
  intro z hz
  have h₁ : z ∈ ((searchCmd o (guessNet V I b a) (min m (Fintype.card V))).rename Sum.inl).writes ∪
      (Cmd.gate (· || ·) (hitCell V I b a) (.inl .found) (hitCell V I b a)).writes := hz
  rcases Finset.mem_union.mp h₁ with h | h
  · obtain ⟨z', hz', e⟩ := @mem_writes_rename _ _ _ _ Sum.inl
      (searchCmd o (guessNet V I b a) (min m (Fintype.card V))) z |>.mp h
    subst e
    exact search_written 0 (min m (Fintype.card V) + 1) z'
      ((searchInto o (guessNet V I b a) (min m (Fintype.card V))).writes z' hz')
  · obtain rfl : z = hitCell V I b a := Finset.mem_singleton.mp h
    exact trivial

/-- The levels of the types below `k` write only cells of `Written k`. -/
lemma typeLevels_writes (o : Emit.Order V) (m : ℕ) : ∀ k : ℕ,
    ∀ z ∈ (typeLevels V I b a o m k).writes, Written V I b a k z
  | 0 => fun z hz => searchAt_writes o m z hz
  | k+1 => by
      intro z hz
      have h₁ : z ∈ (Level.run (repsLevel V I b a k) (Fintype.card (Option (V × V)))
        (Enum.items (Option (V × V))) (.inr .hit) (typeLevels V I b a o m k)).writes := hz
      rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ h₁) with h | h
      · rw [Level.cells] at h
        rcases Finset.mem_union.mp h with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · obtain ⟨t, _, e⟩ := List.mem_toFinset.mp hc
            subst e
            exact Nat.lt_succ_self k
          · obtain ⟨t, _, e⟩ := List.mem_toFinset.mp hc
            subst e
            exact Nat.lt_succ_self k
        · exact trivial
      · exact (typeLevels_writes o m k z h).mono (Nat.le_succ k)

/-- The guess search writes only the cells of the two label levels and `Written a`. -/
lemma guessCmd_writes (o : Emit.Order V) (m : ℕ) : ∀ z ∈ (guessCmd V I b a o m).writes,
    z ∈ (anchorLevel V I b a).cells (Enum.items V) ∨
    z ∈ (secondLevel V I b a).cells (Enum.items V) ∨ Written V I b a a z := by
  intro z hz
  have h₁ : z ∈ (Level.run (anchorLevel V I b a) (Fintype.card V) (Enum.items V) (.inr .hit)
    (Level.run (secondLevel V I b a) (Fintype.card V) (Enum.items V) (.inr .hit)
      (typeLevels V I b a o m a))).writes := hz
  rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ h₁) with h | h
  · exact Or.inl h
  · rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ h) with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (typeLevels_writes o m a z h'))

end Writes

section Apart
variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] {b a : ℕ}

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The anchor cells are never written by the levels of the types. -/
lemma not_written_anchor (k : ℕ) (v : V) : ¬ Written V I b a k (anchorCell V I b a v) := by
  intro h
  exact (show False from h).elim

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The second-label cells are never written by the levels of the types. -/
lemma not_written_second (k : ℕ) (v : V) : ¬ Written V I b a k (secondCell V I b a v) := by
  intro h
  exact (show False from h).elim

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The zero cell is never written. -/
lemma not_written_zero (k : ℕ) : ¬ Written V I b a k (.inl .zero) := by
  intro h
  exact (show False from h).elim

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The data cells are never written. -/
lemma not_written_data (k : ℕ) (i : Address V I b) :
    ¬ Written V I b a k (.inl (.input (.inl i))) := by
  intro h
  exact (show False from h).elim

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The representative cells of type `k` are not written by the levels below it. -/
lemma not_written_rep (k : ℕ) (t : Option (V × V)) :
    ¬ Written V I b a k (repCell V I b a k t) := by
  intro h
  exact Nat.lt_irrefl k h

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The representative cells of a type from `k` on are not written by the levels below `k`. -/
lemma not_written_rep_le (k j : ℕ) (t : Option (V × V)) :
    ¬ Written V I b a k (repCell V I b a (k + j) t) := by
  intro h
  exact Nat.not_lt_of_le (Nat.le_add_right k j) h

/-- The level of type `k` is apart for the levels of the types below it. -/
lemma repsLevel_apart (o : Emit.Order V) (m : ℕ) (k : ℕ) :
    (repsLevel V I b a k).Apart (.inr .hit) (typeLevels V I b a o m k)
      (Enum.items (Option (V × V))) where
  nodup := Enum.nodup
  wait := fun t t' e => by
    simp only [repsLevel] at e
    exact (Aux.waitReps.inj (Sum.inr.inj e)).2
  cur := fun t t' e => by
    simp only [repsLevel, repCell] at e
    exact (GuessSlot.reps.inj (Sum.inr.inj (Slot.input.inj (Sum.inl.inj e)))).2
  cross := fun t t' => by simp [repsLevel, repCell]
  flags := fun t => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [repsLevel, repCell]
  apart := by simp [repsLevel]
  hitCells := ⟨by simp [repsLevel], by simp [repsLevel]⟩
  fromHit := fun t => ⟨by simp [repsLevel], by simp [repsLevel, repCell]⟩
  body := by
    intro z hz t
    have ho := typeLevels_writes o m k z hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      subst e
      exact Nat.lt_irrefl k ho
    · intro e
      subst e
      exact Nat.lt_irrefl k ho
    · intro e
      subst e
      exact Nat.lt_irrefl k ho
    · intro e
      subst e
      exact Nat.lt_irrefl k ho

/-- The second-label level is apart for the levels of the types. -/
lemma secondLevel_apart (o : Emit.Order V) (m : ℕ) :
    (secondLevel V I b a).Apart (.inr .hit) (typeLevels V I b a o m a) (Enum.items V) where
  nodup := Enum.nodup
  wait := fun v v' e => by
    simp only [secondLevel] at e
    exact Aux.waitSecond.inj (Sum.inr.inj e)
  cur := fun v v' e => by
    simp only [secondLevel, secondCell] at e
    exact GuessSlot.second.inj (Sum.inr.inj (Slot.input.inj (Sum.inl.inj e)))
  cross := fun v v' => by simp [secondLevel, secondCell]
  flags := fun v => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [secondLevel, secondCell]
  apart := by simp [secondLevel]
  hitCells := ⟨by simp [secondLevel], by simp [secondLevel]⟩
  fromHit := fun v => ⟨by simp [secondLevel], by simp [secondLevel, secondCell]⟩
  body := by
    intro z hz v
    have ho := typeLevels_writes o m a z hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e; subst e; exact (show False from ho).elim
    · intro e
      subst e
      exact not_written_second a v ho
    · intro e; subst e; exact (show False from ho).elim
    · intro e; subst e; exact (show False from ho).elim

/-- The anchor level is apart for the second-label level around the levels of the types. -/
lemma anchorLevel_apart (o : Emit.Order V) (m : ℕ) :
    (anchorLevel V I b a).Apart (.inr .hit)
      (Level.run (secondLevel V I b a) (Fintype.card V) (Enum.items V) (.inr .hit)
        (typeLevels V I b a o m a)) (Enum.items V) where
  nodup := Enum.nodup
  wait := fun v v' e => by
    simp only [anchorLevel] at e
    exact Aux.waitAnchor.inj (Sum.inr.inj e)
  cur := fun v v' e => by
    simp only [anchorLevel, anchorCell] at e
    exact GuessSlot.anchor.inj (Sum.inr.inj (Slot.input.inj (Sum.inl.inj e)))
  cross := fun v v' => by simp [anchorLevel, anchorCell]
  flags := fun v => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [anchorLevel, anchorCell]
  apart := by simp [anchorLevel]
  hitCells := ⟨by simp [anchorLevel], by simp [anchorLevel]⟩
  fromHit := fun v => ⟨by simp [anchorLevel], by simp [anchorLevel, anchorCell]⟩
  body := by
    intro z hz v
    have h₁ : z ∈ (Level.run (secondLevel V I b a) (Fintype.card V) (Enum.items V) (.inr .hit)
      (typeLevels V I b a o m a)).writes := hz
    rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ h₁) with h | h
    · rcases @Level.mem_cells_iff _ _ _ _ _ z |>.mp h with
        (⟨v', _, e⟩ | ⟨v', _, e⟩ | rfl | rfl)
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (intro e'; subst e'; simp [anchorLevel, anchorCell, secondLevel, secondCell])
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (intro e'; subst e'; simp [anchorLevel, anchorCell, secondLevel, secondCell])
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (intro e'; subst e'; simp [anchorLevel, anchorCell, secondLevel, secondCell])
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (intro e'; subst e'; simp [anchorLevel, anchorCell, secondLevel, secondCell])
    · have ho := typeLevels_writes o m a z h
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e; subst e; exact (show False from ho).elim
      · intro e
        subst e
        exact not_written_anchor a v ho
      · intro e; subst e; exact (show False from ho).elim
      · intro e; subst e; exact (show False from ho).elim

end Apart

end ATSPCore.Cells
