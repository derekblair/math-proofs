import MathProofs.ATSPCore.TypedGuessRecognition
import MathProofs.ATSPCore.CellEnumerate
import MathProofs.ATSPCore.CellRename

/-! The guess search on cells. One enumeration level per component of the guess:
the anchor column outermost, then the second label, then one level per type,
the deletion search for the guess on the cells innermost. The cursor of each
level is the search's input cells for that component, so the innermost search
reads the current guess where it lies, and the levels enumerate the guess space
as a mixed-radix product with code and cells linear in each factor. The search
stops with the hit cell and the found core on the search's result cells, or
after every guess has been rejected, which is exactly when the abstract guess
search of `Typed` fails. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit Emit
open scoped Classical

/-- The scratch cells of the guess search besides those of the deletion search:
the pending cells and the two flags of the anchor level, of the second-label
level and of the level of each type, and the hit cell. -/
inductive GuessAux (V : Type) (a : ℕ)
  | waitAnchor (v : V)
  | seenAnchor
  | goAnchor
  | waitSecond (v : V)
  | seenSecond
  | goSecond
  | waitReps (i : Fin a) (t : Option (V × V))
  | seenReps (i : Fin a)
  | goReps (i : Fin a)
  | hit

/-- The store of the guess search: the cells of the deletion search for a
guess, and the scratch. -/
abbrev GCell (V I : Type) (b a : ℕ) := Slot (Address V I b ⊕ GuessSlot V a) V ⊕ GuessAux V a

set_option synthInstance.maxSize 256

variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] (b a : ℕ)

local notation "n₀" => Fintype.card V

/-! ### The command -/

/-- The anchor cells of the guess: the cursor of the anchor level. -/
def anchorCell (V I : Type) (b a : ℕ) (v : V) : GCell V I b a :=
  .inl (.input (.inr (GuessSlot.anchor v)))

/-- The second-label cells of the guess: the cursor of the second level. -/
def secondCell (V I : Type) (b a : ℕ) (v : V) : GCell V I b a :=
  .inl (.input (.inr (GuessSlot.second v)))

/-- The representative cells of type `i`: the cursor of the level of that type. -/
def repCell (V I : Type) (b a : ℕ) (i : Fin a) (t : Option (V × V)) : GCell V I b a :=
  .inl (.input (.inr (GuessSlot.reps i t)))

/-- The hit cell. -/
def hitCell (V I : Type) (b a : ℕ) : GCell V I b a := .inr .hit

/-- The anchor level. -/
def anchorLevel (V I : Type) (b a : ℕ) : Level (GCell V I b a) V :=
  ⟨fun v => .inr (.waitAnchor v), anchorCell V I b a, .inr .seenAnchor, .inr .goAnchor⟩

/-- The second-label level. -/
def secondLevel (V I : Type) (b a : ℕ) : Level (GCell V I b a) V :=
  ⟨fun v => .inr (.waitSecond v), secondCell V I b a, .inr .seenSecond, .inr .goSecond⟩

/-- The level of the representatives of type `i`. -/
def repsLevel (V I : Type) (b a : ℕ) (i : Fin a) : Level (GCell V I b a) (Option (V × V)) :=
  ⟨fun t => .inr (.waitReps i t), repCell V I b a i, .inr (.seenReps i), .inr (.goReps i)⟩

/-- The deletion search for the guess on the cells; a found core raises the hit cell. -/
def guessSearchAt (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) (o : Emit.Order V) (m : ℕ) : Cmd (GCell V I b a) :=
  .seq ((searchCmd o (guessNet V I b a) (min m (Fintype.card V))).rename Sum.inl)
    (.gate (· || ·) (hitCell V I b a) (.inl .found) (hitCell V I b a))

/-- The levels of the types below the `k`-th one, the highest outermost, around the
search. -/
def typeLevels (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) (o : Emit.Order V) (m : ℕ) : (k : ℕ) → k ≤ a → Cmd (GCell V I b a)
  | 0, _ => guessSearchAt V I b a o m
  | k+1, hk => Level.run (repsLevel V I b a ⟨k, hk⟩) (Fintype.card (Option (V × V)))
      (Enum.items (Option (V × V))) (hitCell V I b a) (typeLevels V I b a o m k (Nat.le_of_succ_le hk))

/-- The levels of the types and the second label. -/
def secondRun (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) (o : Emit.Order V) (m : ℕ) : Cmd (GCell V I b a) :=
  Level.run (secondLevel V I b a) (Fintype.card V) (Enum.items V) (hitCell V I b a)
    (typeLevels V I b a o m a le_rfl)

/-- The guess search: the anchor column outermost. -/
def guessSearchCmd (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) (o : Emit.Order V) (m : ℕ) : Cmd (GCell V I b a) :=
  Level.run (anchorLevel V I b a) (Fintype.card V) (Enum.items V) (hitCell V I b a)
    (secondRun V I b a o m)

/-- The steps of one level over `r` elements around a body of at most `t` steps. -/
def levelTime (r t : ℕ) : ℕ := (r+1) * (t + 5*r + 5) + 2*r + 3

/-- The steps of the search body: the search with its initialization, and the hit gate. -/
def searchTime (n a b m : ℕ) : ℕ :=
  (7*n+7) * time n (gOracleCost n (guessCost n a b)) (a-1) (min m n) + n + 3

/-- The steps of the levels of the types below the `k`-th one. -/
def typesTime (n a b m : ℕ) : ℕ → ℕ
  | 0 => searchTime n a b m
  | k+1 => levelTime (n*n+1) (typesTime n a b m k)

/-- The steps of the guess search. -/
def guessTime (n a b m : ℕ) : ℕ := levelTime n (levelTime n (typesTime n a b m a))

/-- The code of the search body. -/
def guessSearchCode (n g : ℕ) : ℕ := (n+1) * (2*g + 24*n + 43) + 2*n + 6

/-- The code of the levels of the types below the `k`-th one. -/
def typesCode (n g : ℕ) : ℕ → ℕ
  | 0 => guessSearchCode n g
  | k+1 => typesCode n g k + 12*(n*n+1) + 23

/-- The code of the guess search. -/
def guessCmdCode (n g a : ℕ) : ℕ := typesCode n g a + 24*n + 46

/-- The cells the search may mention besides the inputs: its registers, its shared
cells and its frames, the pending cells of the levels, which are as many as the
guess's cells, the flags of the levels and the hit cell. -/
def guessCells (n g d a : ℕ) : ℕ :=
  g + n + 2 + (d+1)*(5*n+4) + (2*n + a*(n*n+1)) + 2*a + 5

/-! ### Cells -/

/-- The data cells hold the fields of the instance and the zero cell is clear. -/
structure GuessLoaded (V I : Type) (b a : ℕ) (A : Instance V I b) (s : Store (GCell V I b a)) : Prop where
  zero : s (.inl .zero) = false
  input : ∀ i, s (.inl (.input (.inl i))) = fields A i

/-- The cells `GuessLoaded` reads: the zero cell and the data. -/
def GuessData (V I : Type) (b a : ℕ) : GCell V I b a → Prop
  | .inl .zero => True
  | .inl (.input (.inl _)) => True
  | _ => False

/-- The cells of the search's answer: the success flag and the returned set. -/
def AnswerCell (V I : Type) (b a : ℕ) : GCell V I b a → Prop
  | .inl .found => True
  | .inl (.result _) => True
  | _ => False

/-- The cells that the search and the levels of the types below the `k`-th one may
write besides their own: the search's cells, the representative cells of the types
below `k`, the scratch of their levels and the hit cell. Never the zero cell, the
data, the anchor or the second label. -/
def Written (V I : Type) (b a k : ℕ) : GCell V I b a → Prop
  | .inl .zero => False
  | .inl (.input (.inl _)) => False
  | .inl (.input (.inr (.anchor _))) => False
  | .inl (.input (.inr (.second _))) => False
  | .inl (.input (.inr (.reps i _))) => i.val < k
  | .inl _ => True
  | .inr (.waitReps i _) => i.val < k
  | .inr (.seenReps i) => i.val < k
  | .inr (.goReps i) => i.val < k
  | .inr .hit => True
  | _ => False

/-- The cursor cells of the levels around those of the types below the `k`-th one:
the anchor column, the second label and the types from `k` on. -/
inductive GuessFixed (V I : Type) (b a k : ℕ) : GCell V I b a → Prop
  | anchor (v : V) : GuessFixed V I b a k (anchorCell V I b a v)
  | second (v : V) : k ≤ a → GuessFixed V I b a k (secondCell V I b a v)
  | reps (j : Fin a) (t : Option (V × V)) : k ≤ j.val → GuessFixed V I b a k (repCell V I b a j t)

/-- The anchor cells: what the levels of the types and of the second label leave alone. -/
abbrev Anchored (V I : Type) (b a : ℕ) := GuessFixed V I b a (a+1)

section Cells
variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] {b a : ℕ}

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells of the types below `k` are among those of the types below `k'`. -/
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

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A written cell is no data cell. -/
lemma written_not_data {k : ℕ} {z : GCell V I b a} (h : Written V I b a k z) : ¬ GuessData V I b a z := by
  cases z with
  | inl z' =>
    cases z' with
    | zero => exact fun hd => h
    | input i =>
      cases i with
      | inl i' => exact fun hd => h
      | inr g => exact fun hd => hd
    | tape t => exact fun hd => hd
    | found => exact fun hd => hd
    | result v => exact fun hd => hd
    | mask j v => exact fun hd => hd
    | out j v => exact fun hd => hd
    | wait j v => exact fun hd => hd
    | cur j v => exact fun hd => hd
    | both j v => exact fun hd => hd
    | bad j => exact fun hd => hd
    | seen j => exact fun hd => hd
    | hit j => exact fun hd => hd
    | go j => exact fun hd => hd
  | inr z' => exact fun hd => hd

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The hit cell is no data cell and no answer cell. -/
lemma hit_not {z : GCell V I b a} (e : z = hitCell V I b a) :
    ¬ GuessData V I b a z ∧ ¬ AnswerCell V I b a z := by
  subst e
  exact ⟨fun h => h, fun h => h⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A fixed cell is not the hit cell. -/
lemma GuessFixed.not_hit {k : ℕ} {z : GCell V I b a} (h : GuessFixed V I b a k z) : z ≠ hitCell V I b a := by
  cases h <;> simp [hitCell, anchorCell, secondCell, repCell]

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A fixed cell of the levels around the types from `k'` on is no written cell of
the types below `k` when `k ≤ k'`. -/
lemma GuessFixed.not_written {k k' : ℕ} (hk : k ≤ k') {z : GCell V I b a} (h : GuessFixed V I b a k' z) :
    ¬ Written V I b a k z := by
  cases h with
  | anchor v => intro w; exact w
  | second v hle => intro w; exact w
  | reps j t hj => intro w; exact absurd w (by simp only [Written, repCell]; omega)

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The anchor cells are no written cells. -/
lemma Anchored.not_written {k : ℕ} {z : GCell V I b a} (h : Anchored V I b a z) :
    ¬ Written V I b a k z := by
  cases h with
  | anchor v => intro w; exact w
  | second v hle => exact absurd hle (by omega)
  | reps j t hj => exact absurd hj (by simp)

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells of the anchor level are no data cells, no answer cells and not the hit cell. -/
lemma anchor_quiet {l : List V} {z : GCell V I b a} (h : z ∈ (anchorLevel V I b a).cells l) :
    ¬ GuessData V I b a z ∧ ¬ AnswerCell V I b a z ∧ z ≠ hitCell V I b a := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;> subst e
  · exact ⟨fun h => h, fun h => h, by simp [anchorLevel, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [anchorLevel, anchorCell, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [anchorLevel, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [anchorLevel, hitCell]⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells of the second-label level are no data cells, no answer cells and not the
hit cell. -/
lemma second_quiet {l : List V} {z : GCell V I b a} (h : z ∈ (secondLevel V I b a).cells l) :
    ¬ GuessData V I b a z ∧ ¬ AnswerCell V I b a z ∧ z ≠ hitCell V I b a := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;> subst e
  · exact ⟨fun h => h, fun h => h, by simp [secondLevel, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [secondLevel, secondCell, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [secondLevel, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [secondLevel, hitCell]⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells of the level of a type are no data cells, no answer cells and not the hit
cell. -/
lemma reps_quiet {i : Fin a} {l : List (Option (V × V))} {z : GCell V I b a}
    (h : z ∈ (repsLevel V I b a i).cells l) :
    ¬ GuessData V I b a z ∧ ¬ AnswerCell V I b a z ∧ z ≠ hitCell V I b a := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;> subst e
  · exact ⟨fun h => h, fun h => h, by simp [repsLevel, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [repsLevel, repCell, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [repsLevel, hitCell]⟩
  · exact ⟨fun h => h, fun h => h, by simp [repsLevel, hitCell]⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- `GuessLoaded` depends only on the data cells. -/
lemma GuessLoaded.congr {A : Instance V I b} {s s' : Store (GCell V I b a)}
    (h : ∀ z, GuessData V I b a z → s' z = s z) (hl : GuessLoaded V I b a A s) : GuessLoaded V I b a A s' :=
  ⟨(h (.inl .zero) trivial).trans hl.zero,
    fun i => (h (.inl (.input (.inl i))) trivial).trans (hl.input i)⟩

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

/-- A cell the search body writes is a written cell of the empty level. -/
lemma guessSearchAt_writes (o : Emit.Order V) (m : ℕ) {z : GCell V I b a}
    (hz : z ∈ (guessSearchAt V I b a o m).writes) : Written V I b a 0 z := by
  have h₁ : z ∈ ((searchCmd o (guessNet V I b a) (min m (Fintype.card V))).rename Sum.inl).writes ∪
    (Cmd.gate (· || ·) (hitCell V I b a) (.inl .found) (hitCell V I b a)).writes := hz
  rcases Finset.mem_union.mp h₁ with h | h
  · obtain ⟨z', hz', e⟩ := mem_writes_rename Sum.inl
      (searchCmd o (guessNet V I b a) (min m (Fintype.card V))) z |>.mp h
    subst e
    exact search_written 0 (min m (Fintype.card V) + 1) z'
      ((searchInto o (guessNet V I b a) (min m (Fintype.card V))).writes z' hz')
  · obtain rfl : z = hitCell V I b a := Finset.mem_singleton.mp h
    exact trivial

/-- The levels of the types below `k` write only cells of `Written k`. -/
lemma typeLevels_writes (o : Emit.Order V) (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    ∀ z ∈ (typeLevels V I b a o m k hk).writes, Written V I b a k z
  | 0, _, z, hz => guessSearchAt_writes o m hz
  | k+1, hk, z, hz => by
      have h₁ : z ∈ (Level.run (repsLevel V I b a ⟨k, hk⟩)
        (Fintype.card (Option (V × V))) (Enum.items (Option (V × V))) (hitCell V I b a)
        (typeLevels V I b a o m k (Nat.le_of_succ_le hk))).writes := hz
      rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ h₁) with h | h
      · rcases (Level.mem_cells_iff _ _ z).mp h with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;>
          subst e <;> exact Nat.lt_succ_self k
      · exact (typeLevels_writes o m k (Nat.le_of_succ_le hk) z h).mono (Nat.le_succ k)

/-- The levels of the types and the second label write only the cells of the
second-label level and the written cells of the types. -/
lemma secondRun_writes (o : Emit.Order V) (m : ℕ) {z : GCell V I b a}
    (hz : z ∈ (secondRun V I b a o m).writes) :
    z ∈ (secondLevel V I b a).cells (Enum.items V) ∨ Written V I b a a z := by
  rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ hz) with h | h
  · exact Or.inl h
  · exact Or.inr (typeLevels_writes o m a le_rfl z h)

/-- The guess search writes only the cells of the two label levels and the written
cells of the types. -/
lemma guessSearchCmd_writes (o : Emit.Order V) (m : ℕ) {z : GCell V I b a}
    (hz : z ∈ (guessSearchCmd V I b a o m).writes) :
    z ∈ (anchorLevel V I b a).cells (Enum.items V) ∨
    z ∈ (secondLevel V I b a).cells (Enum.items V) ∨ Written V I b a a z := by
  rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ hz) with h | h
  · exact Or.inl h
  · rcases secondRun_writes o m h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

/-- The levels of the types below `k` never write a data cell. -/
lemma typeLevels_dataFree (o : Emit.Order V) (m : ℕ) (k : ℕ) (hk : k ≤ a) {z : GCell V I b a}
    (hz : z ∈ (typeLevels V I b a o m k hk).writes) : ¬ GuessData V I b a z :=
  written_not_data (typeLevels_writes o m k hk z hz)

/-- The levels of the types and the second label never write a data cell. -/
lemma secondRun_dataFree (o : Emit.Order V) (m : ℕ) {z : GCell V I b a}
    (hz : z ∈ (secondRun V I b a o m).writes) : ¬ GuessData V I b a z := by
  rcases secondRun_writes o m hz with h | h
  · exact (second_quiet h).1
  · exact written_not_data h

/-- The guess search never writes a data cell. -/
lemma guessSearchCmd_dataFree (o : Emit.Order V) (m : ℕ) {z : GCell V I b a}
    (hz : z ∈ (guessSearchCmd V I b a o m).writes) : ¬ GuessData V I b a z := by
  rcases guessSearchCmd_writes o m hz with h | h | h
  · exact (anchor_quiet h).1
  · exact (second_quiet h).1
  · exact written_not_data h

omit [Fintype I] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The fixed cells of the levels below type `i` are no cells of the level of type `i`. -/
lemma repsLevel_fixed {i : Fin a} {z : GCell V I b a} (h : GuessFixed V I b a (i.val+1) z) :
    z ∉ (repsLevel V I b a i).cells (Enum.items (Option (V × V))) := by
  intro hz
  rcases (Level.mem_cells_iff _ _ z).mp hz with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;> subst e
  · cases h
  · cases h with
    | reps j t hj => simp at hj
  · cases h
  · cases h

omit [Fintype I] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The anchor cells are no cells of the second-label level. -/
lemma secondLevel_anchored {z : GCell V I b a} (h : Anchored V I b a z) :
    z ∉ (secondLevel V I b a).cells (Enum.items V) := by
  intro hz
  rcases (Level.mem_cells_iff _ _ z).mp hz with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;> subst e
  · cases h
  · cases h with
    | second v hle => simp at hle
  · cases h
  · cases h

end Cells

/-! ### The levels are apart from their bodies -/

section Apart
variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] {b a : ℕ}

/-- No cell the levels of the types below type `i` write is a cell of the level of
type `i`. -/
lemma repsLevel_body (o : Emit.Order V) (m : ℕ) (i : Fin a) {z : GCell V I b a}
    (hz : z ∈ (typeLevels V I b a o m i.val (Nat.le_of_succ_le i.isLt)).writes) (t : Option (V × V)) :
    z ≠ Sum.inr (.waitReps i t) ∧ z ≠ repCell V I b a i t ∧ z ≠ Sum.inr (GuessAux.seenReps i) ∧
      z ≠ Sum.inr (GuessAux.goReps i) := by
  have ho := typeLevels_writes o m i.val (Nat.le_of_succ_le i.isLt) z hz
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
    exact (Nat.lt_irrefl _ ho).elim

/-- No cell the levels of the types write is a cell of the second-label level. -/
lemma secondLevel_body (o : Emit.Order V) (m : ℕ) {z : GCell V I b a}
    (hz : z ∈ (typeLevels V I b a o m a le_rfl).writes) (v : V) :
    z ≠ Sum.inr (.waitSecond v) ∧ z ≠ secondCell V I b a v ∧ z ≠ Sum.inr GuessAux.seenSecond ∧
      z ≠ Sum.inr GuessAux.goSecond := by
  have ho := typeLevels_writes o m a le_rfl z hz
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> exact ho

/-- No cell the second-label level writes is a cell of the anchor level. -/
lemma anchorLevel_body (o : Emit.Order V) (m : ℕ) {z : GCell V I b a}
    (hz : z ∈ (secondRun V I b a o m).writes) (v : V) :
    z ≠ Sum.inr (.waitAnchor v) ∧ z ≠ anchorCell V I b a v ∧ z ≠ Sum.inr GuessAux.seenAnchor ∧
      z ≠ Sum.inr GuessAux.goAnchor := by
  rcases secondRun_writes o m hz with h | h
  · rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v', _, e⟩ | ⟨v', _, e⟩ | e | e) <;> subst e
    · simp [anchorCell, secondLevel]
    · simp [anchorCell, secondLevel, secondCell]
    · simp [anchorCell, secondLevel]
    · simp [anchorCell, secondLevel]
  · have ho := h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> exact ho

/-- The level of type `i` is apart for the levels of the types below it. -/
lemma repsLevel_apart (o : Emit.Order V) (m : ℕ) (i : Fin a) :
    (repsLevel V I b a i).Apart (hitCell V I b a) (typeLevels V I b a o m i.val (Nat.le_of_succ_le i.isLt))
      (Enum.items (Option (V × V))) where
  nodup := Enum.nodup
  wait := fun t t' e => (GuessAux.waitReps.inj (Sum.inr.inj e)).2
  cur := fun t t' e => (GuessSlot.reps.inj (Sum.inr.inj (Slot.input.inj (Sum.inl.inj e)))).2
  cross := fun t t' => by simp [repsLevel, repCell]
  flags := fun t => ⟨by simp [repsLevel], by simp [repsLevel, repCell], by simp [repsLevel],
    by simp [repsLevel, repCell]⟩
  apart := by simp [repsLevel]
  hitCells := by simp [repsLevel, hitCell]
  fromHit := fun t => ⟨by simp [repsLevel, hitCell], by simp [repsLevel, hitCell, repCell]⟩
  body := fun z hz t => repsLevel_body o m i hz t

/-- The second-label level is apart for the levels of the types. -/
lemma secondLevel_apart (o : Emit.Order V) (m : ℕ) :
    (secondLevel V I b a).Apart (hitCell V I b a) (typeLevels V I b a o m a le_rfl) (Enum.items V) where
  nodup := Enum.nodup
  wait := fun v v' e => GuessAux.waitSecond.inj (Sum.inr.inj e)
  cur := fun v v' e => GuessSlot.second.inj (Sum.inr.inj (Slot.input.inj (Sum.inl.inj e)))
  cross := fun v v' => by simp [secondLevel, secondCell]
  flags := fun v => ⟨by simp [secondLevel], by simp [secondLevel, secondCell], by simp [secondLevel],
    by simp [secondLevel, secondCell]⟩
  apart := by simp [secondLevel]
  hitCells := by simp [secondLevel, hitCell]
  fromHit := fun v => ⟨by simp [secondLevel, hitCell], by simp [secondLevel, hitCell, secondCell]⟩
  body := fun z hz v => secondLevel_body o m hz v

/-- The anchor level is apart for the second-label level around the levels of the types. -/
lemma anchorLevel_apart (o : Emit.Order V) (m : ℕ) :
    (anchorLevel V I b a).Apart (hitCell V I b a) (secondRun V I b a o m) (Enum.items V) where
  nodup := Enum.nodup
  wait := fun v v' e => GuessAux.waitAnchor.inj (Sum.inr.inj e)
  cur := fun v v' e => GuessSlot.anchor.inj (Sum.inr.inj (Slot.input.inj (Sum.inl.inj e)))
  cross := fun v v' => by simp [anchorLevel, anchorCell]
  flags := fun v => ⟨by simp [anchorLevel], by simp [anchorLevel, anchorCell], by simp [anchorLevel],
    by simp [anchorLevel, anchorCell]⟩
  apart := by simp [anchorLevel]
  hitCells := by simp [anchorLevel, hitCell]
  fromHit := fun v => ⟨by simp [anchorLevel, hitCell], by simp [anchorLevel, hitCell, anchorCell]⟩
  body := fun z hz v => anchorLevel_body o m hz v

end Apart

/-! ### The simulation -/

section Simulation
variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] {b a : ℕ}

/-- The deletion search for the guess `g` fails. -/
def Rejected (A : Instance V I b) (a m : ℕ) (g : Typed.Guess V a) : Prop :=
  ATSPCore.search (Typed.conflict A.w g) m univ = none

/-- The core `S` found for some guess on the result cells of the search. -/
structure GuessFound (V I : Type) [Fintype V] (b a m : ℕ) (A : Instance V I b) (S : Finset V)
    (s : Store (GCell V I b a)) : Prop where
  found : s (.inl .found) = true
  result : ∀ v, s (.inl (.result v)) = vector S v
  core : Typed.Core A.w a S
  size : Fintype.card V ≤ S.card + m

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The answer cells are no cells of a level. -/
lemma answer_not_cells {L : Level (GCell V I b a) α} {l : List α} {z : GCell V I b a}
    (hc : ∀ z ∈ L.cells l, ¬ AnswerCell V I b a z) (hz : AnswerCell V I b a z) : z ∉ L.cells l :=
  fun h => hc z h hz

omit [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- What is found survives changes outside the answer cells. -/
lemma GuessFound.congr {A : Instance V I b} {m : ℕ} {S : Finset V} {s s' : Store (GCell V I b a)}
    (h : ∀ z, AnswerCell V I b a z → s' z = s z) (hf : GuessFound V I b a m A S s) : GuessFound V I b a m A S s' :=
  ⟨(h (.inl .found) trivial).trans hf.found,
    fun v => (h (.inl (.result v)) trivial).trans (hf.result v), hf.core, hf.size⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The answer of a store whose success flag is set. -/
lemma answer_of_found {X : Type} {s : Store (Slot X V)} (h : s .found = true) :
    answer s = some fun v => s (.result v) := by
  unfold answer
  rw [h]
  simp

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The answer of a store whose success flag is clear. -/
lemma answer_of_clear {X : Type} {s : Store (Slot X V)} (h : s .found = false) : answer s = none := by
  unfold answer
  rw [h]
  simp

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The guess on the cursor cells of the levels from the `k`-th type up: the anchor
column, the second label and the representatives of the types from `k` on. -/
def Matches (V I : Type) (b a : ℕ) (s : Store (GCell V I b a)) (k : ℕ) (g : Typed.Guess V a) : Prop :=
  (∀ v, s (anchorCell V I b a v) = guessBits g (.anchor v)) ∧
  (∀ v, s (secondCell V I b a v) = guessBits g (.second v)) ∧
  ∀ j : Fin a, k ≤ j.val → ∀ t, s (repCell V I b a j t) = guessBits g (.reps j t)

/-- The guess with the representatives of type `k` replaced. -/
def withRep (g : Typed.Guess V a) (k : Fin a) (x : Option (V × V)) : Typed.Guess V a :=
  (g.1, g.2.1, fun j => if j = k then x else g.2.2 j)

/-- The guess with the second label replaced. -/
def withSecond (g : Typed.Guess V a) (x : V) : Typed.Guess V a := (g.1, x, g.2.2)

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A proposition decided by any instance is decided to true. The instance is an
ordinary argument, so it is read from the bits compared, never synthesized: the
bits of a guess decide with the classical instances of their module. -/
lemma bits_true {p : Prop} {inst : Decidable p} (h : p) : @decide p inst = true := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A proposition decided to true by any instance holds. -/
lemma bits_of_true {p : Prop} {inst : Decidable p} (h : @decide p inst = true) : p := by
  cases inst with
  | isTrue hp => exact hp
  | isFalse _ => exact Bool.noConfusion h

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A decided proposition follows from a decided equality of bits. -/
lemma decide_of_eq {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : @decide p ip = @decide q iq)
    (hp : p) : q := bits_of_true (h ▸ bits_true hp)

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- Replacing the representatives of a type by their value keeps the guess. -/
lemma withRep_self (g : Typed.Guess V a) (k : Fin a) : withRep g k (g.2.2 k) = g := by
  show (g.1, g.2.1, fun j => if j = k then g.2.2 k else g.2.2 j) = g
  rw [Prod.ext_iff]
  refine ⟨rfl, ?_⟩
  rw [Prod.ext_iff]
  refine ⟨rfl, ?_⟩
  funext j
  by_cases h : j = k <;> simp [h]

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- Replacing the second label by its value keeps the guess. -/
lemma withSecond_self (g : Typed.Guess V a) {x : V} (h : x = g.2.1) : withSecond g x = g := by
  show (g.1, x, g.2.2) = g
  rw [Prod.ext_iff]
  exact ⟨rfl, Prod.ext_iff.mpr ⟨h, rfl⟩⟩

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- The other types of a guess with replaced representatives are those of the guess. -/
lemma withRep_ne (g : Typed.Guess V a) (k : Fin a) (x : Option (V × V)) {j : Fin a} (h : j ≠ k) :
    (withRep g k x).2.2 j = g.2.2 j := by
  show (if j = k then x else g.2.2 j) = g.2.2 j
  rw [ite_eq_right h]

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- The replaced representatives of a type. -/
lemma reps_withRep (g : Typed.Guess V a) (k : Fin a) (x : Option (V × V)) :
    (withRep g k x).2.2 k = x := by
  show (if k = k then x else g.2.2 k) = x
  rw [ite_eq_left rfl]

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- The anchor and second-label bits do not depend on the representatives. -/
lemma guessBits_anchor_withRep (g : Typed.Guess V a) (k : Fin a) (x : Option (V × V)) (v : V) :
    guessBits (withRep g k x) (.anchor v) = guessBits g (.anchor v) := rfl

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- The second-label bits do not depend on the representatives. -/
lemma guessBits_second_withRep (g : Typed.Guess V a) (k : Fin a) (x : Option (V × V)) (v : V) :
    guessBits (withRep g k x) (.second v) = guessBits g (.second v) := rfl

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- The anchor bits of a guess with a replaced second label. -/
lemma guessBits_anchor_withSecond (g : Typed.Guess V a) (x v : V) :
    guessBits (withSecond g x) (.anchor v) = guessBits g (.anchor v) := rfl

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- The bits of the other types of a guess with replaced representatives. -/
lemma guessBits_withRep_ne (g : Typed.Guess V a) (k : Fin a) (x : Option (V × V)) {j : Fin a}
    (h : j ≠ k) (t : Option (V × V)) :
    guessBits (withRep g k x) (.reps j t) = guessBits g (.reps j t) := by
  rw [guessBits, guessBits, withRep_ne g k x h]

omit [Fintype V] [Enum V] in
/-- The cursor bit of the representatives of a type is the guess's bit. -/
lemma decide_repBits (g : Typed.Guess V a) (j : Fin a) (x t : Option (V × V)) (h : g.2.2 j = x) :
    (decide (t = x) : Bool) = guessBits g (.reps j t) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro e
    have e' : t = x := bits_of_true e
    rw [guessBits]
    exact bits_true (h.trans e'.symm)
  · intro e
    rw [guessBits] at e
    have e' : g.2.2 j = t := bits_of_true e
    exact bits_true (e'.symm.trans h)

omit [Fintype V] [Enum V] in
/-- The cursor bit of the anchor column is the guess's bit. -/
lemma decide_anchorBits (g : Typed.Guess V a) (c v : V) (h : g.1 = c) :
    (decide (v = c) : Bool) = guessBits g (.anchor v) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro e
    have e' : v = c := bits_of_true e
    rw [guessBits]
    exact bits_true (h.trans e'.symm)
  · intro e
    rw [guessBits] at e
    have e' : g.1 = v := bits_of_true e
    exact bits_true (e'.symm.trans h)

omit [Fintype V] [Enum V] in
/-- The cursor bit of the second label is the guess's bit. -/
lemma decide_secondBits (g : Typed.Guess V a) (x v : V) (h : g.2.1 = x) :
    (decide (v = x) : Bool) = guessBits g (.second v) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro e
    have e' : v = x := bits_of_true e
    rw [guessBits]
    exact bits_true (h.trans e'.symm)
  · intro e
    rw [guessBits] at e
    have e' : g.2.1 = v := bits_of_true e
    exact bits_true (e'.symm.trans h)

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- Two guesses with the same anchor bits agree on the anchor column. -/
lemma anchor_of_bits {g g' : Typed.Guess V a}
    (h : guessBits g (.anchor g.1) = guessBits g' (.anchor g.1)) : g'.1 = g.1 := by
  rw [guessBits, guessBits] at h
  exact decide_of_eq h rfl

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- Two guesses with the same second-label bits agree on the second label. -/
lemma second_of_bits {g g' : Typed.Guess V a}
    (h : guessBits g (.second g.2.1) = guessBits g' (.second g.2.1)) : g'.2.1 = g.2.1 := by
  rw [guessBits, guessBits] at h
  exact decide_of_eq h rfl

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- Two guesses with the same representative bits agree on the representatives. -/
lemma reps_of_bits {g g' : Typed.Guess V a} {j : Fin a}
    (h : guessBits g (.reps j (g.2.2 j)) = guessBits g' (.reps j (g.2.2 j))) : g'.2.2 j = g.2.2 j := by
  rw [guessBits, guessBits] at h
  exact decide_of_eq h rfl

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A guess is determined by its bits: two guesses on the same cells agree. -/
lemma Matches.ext {s : Store (GCell V I b a)} {g g' : Typed.Guess V a}
    (h : Matches V I b a s 0 g) (h' : Matches V I b a s 0 g') : g = g' :=
  Prod.ext_iff.mpr
    ⟨(anchor_of_bits ((h.1 g.1).symm.trans (h'.1 g.1))).symm,
      Prod.ext_iff.mpr
        ⟨(second_of_bits ((h.2.1 g.2.1).symm.trans (h'.2.1 g.2.1))).symm,
          funext fun j =>
            (reps_of_bits ((h.2.2 j (Nat.zero_le j) (g.2.2 j)).symm.trans
              (h'.2.2 j (Nat.zero_le j) (g.2.2 j)))).symm⟩⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- The kept cells of the levels below type `k` agree with the start store and the
cursor of type `k` marks `x`: the guess of the start store with the representatives
of type `k` replaced by `x` is on the cells from type `k` up. -/
lemma Matches.put {s s₁ : Store (GCell V I b a)} {k : Fin a} (hk : k.val + 1 ≤ a)
    {x : Option (V × V)} {g : Typed.Guess V a}
    (h : Matches V I b a s (k.val+1) g)
    (keep : ∀ z, GuessFixed V I b a (k.val+1) z → s₁ z = s z)
    (cur : ∀ t, s₁ (repCell V I b a k t) = (decide (t = x) : Bool)) :
    Matches V I b a s₁ k.val (withRep g k x) :=
  ⟨fun v => by rw [guessBits_anchor_withRep]; exact (keep _ (.anchor v)).trans (h.1 v),
    fun v => by rw [guessBits_second_withRep]; exact (keep _ (.second v hk)).trans (h.2.1 v),
    fun j hkj t => by
      by_cases hj : j = k
      · subst hj
        exact (cur t).trans (decide_repBits (withRep g j x) j x t (reps_withRep g j x))
      · rw [(keep _ (.reps j t (by omega))).trans (h.2.2 j (by omega) t), guessBits_withRep_ne g k x hj t]⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- The second label on the cursor of its level: the guess of the start store with
its second label replaced is on the cells of the types. -/
lemma Matches.second {s s₁ : Store (GCell V I b a)} {x : V} {g : Typed.Guess V a}
    (keep : ∀ z, Anchored V I b a z → s₁ z = s z)
    (hga : ∀ v, s (anchorCell V I b a v) = guessBits g (.anchor v))
    (cur : ∀ v, s₁ (secondCell V I b a v) = (decide (v = x) : Bool)) :
    Matches V I b a s₁ a (withSecond g x) :=
  ⟨fun v => by rw [keep _ (.anchor v), hga v, guessBits_anchor_withSecond],
    fun v => (cur v).trans (decide_secondBits (withSecond g x) x v rfl),
    fun j hj => absurd hj (by simp)⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- The anchor column on the cursor of its level is the anchor column of a guess. -/
lemma Matches.anchored {s : Store (GCell V I b a)} {c : V}
    (cur : ∀ v, s (anchorCell V I b a v) = (decide (v = c) : Bool)) :
    ∃ g : Typed.Guess V a, ∀ v, s (anchorCell V I b a v) = guessBits g (.anchor v) :=
  ⟨(c, c, fun _ => none), fun v => (cur v).trans (decide_anchorBits (c, c, fun _ => none) c v rfl)⟩

/-- The search for one guess: from a store whose guess cells hold the guess, the search
stops with the hit cell and the found core, or has rejected the guess. -/
theorem guessSearchAt_sim (o : Emit.Order V) (A : Instance V I b) (m : ℕ) (g : Typed.Guess V a)
    (s : Store (GCell V I b a)) (hl : GuessLoaded V I b a A s) (hh : s (hitCell V I b a) = false)
    (hm : Matches V I b a s 0 g) :
    ∃ s' t, Runs (guessSearchAt V I b a o m) s s' t ∧
      (s' (hitCell V I b a) = true ∨ Rejected A a m g) ∧
      (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
      t ≤ searchTime (Fintype.card V) a b m := by
  have hi : ∀ i, s (Sum.inl (.input i)) = guessFields A g i := by
    intro i
    cases i with
    | inl i' => exact hl.input i'
    | inr slot =>
      cases slot with
      | anchor v => exact hm.1 v
      | second v => exact hm.2.1 v
      | reps j t => exact hm.2.2 j (Nat.zero_le j) t
  obtain ⟨s₁, u, run, hnone, hsome, bd⟩ :=
    ((cell_guess b a).2 o m).2.2 A g (fun z => s (Sum.inl z)) hl.zero hi
  obtain ⟨s₁', run', eq', keep'⟩ := run.rename Sum.inl_injective s (fun x => rfl)
  have hit₁ : s₁' (hitCell V I b a) = false :=
    (keep' (hitCell V I b a) (fun x e => by simp [hitCell] at e)).trans hh
  have hitGate : Runs (Cmd.gate (· || ·) (hitCell V I b a) (.inl .found) (hitCell V I b a)) s₁'
      (Function.update s₁' (hitCell V I b a) (s₁' (hitCell V I b a) || s₁' (.inl .found))) 1 :=
    Runs.gate _ _ _ _ s₁'
  have h₂hit : Function.update s₁' (hitCell V I b a) (s₁' (hitCell V I b a) || s₁' (.inl .found))
      (hitCell V I b a) = s₁ .found := by
    rw [Function.update_self, hit₁, eq' .found]
    cases s₁ .found <;> rfl
  have h₂found : Function.update s₁' (hitCell V I b a) (s₁' (hitCell V I b a) || s₁' (.inl .found))
      (.inl .found) = s₁ .found := by
    rw [Function.update_of_ne (by simp [hitCell]), eq' .found]
  have h₂result (v : V) : Function.update s₁' (hitCell V I b a)
      (s₁' (hitCell V I b a) || s₁' (.inl .found)) (.inl (.result v)) = s₁ (.result v) := by
    rw [Function.update_of_ne (by simp [hitCell]), eq' _]
  have bd' : u ≤ (7*Fintype.card V+7) * time (Fintype.card V) (gOracleCost (Fintype.card V) (guessCost (Fintype.card V) a b)) (a-1) (min m (Fintype.card V)) + Fintype.card V + 1 := bd
  refine ⟨_, u + 1, run'.seq hitGate, ?_, ?_, by unfold searchTime; omega⟩
  · rw [h₂hit]
    by_cases hf : s₁ .found = true
    · exact Or.inl hf
    · have hf' : s₁ .found = false := by
        cases h : s₁ .found with
        | false => rfl
        | true => exact absurd h hf
      exact Or.inr (hnone.mp (answer_of_clear hf'))
  · intro h
    rw [h₂hit] at h
    obtain ⟨S, hS, core, size⟩ := hsome _ (answer_of_found h)
    exact ⟨S, by rw [h₂found, h],
      fun v => by rw [h₂result, show s₁ (.result v) = vector S v from congrFun hS v], core, size⟩

/-- The levels of the types below the `k`-th one: from a store with a clear hit
cell whose cursor cells from type `k` on hold a guess, the command stops with the
hit cell and the found core, or has rejected every guess that agrees with the
store from type `k` on, in at most `typesTime n a b m k` steps. -/
theorem typeLevels_sim (o : Emit.Order V) (A : Instance V I b) (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    ∀ s : Store (GCell V I b a), GuessLoaded V I b a A s → s (hitCell V I b a) = false →
    (∃ g, Matches V I b a s k g) →
    ∃ s' t, Runs (typeLevels V I b a o m k hk) s s' t ∧
      (s' (hitCell V I b a) = true ∨ ∀ g, Matches V I b a s k g → Rejected A a m g) ∧
      (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
      t ≤ typesTime (Fintype.card V) a b m k := by
  intro k
  induction k with
  | zero =>
    intro _ s hl hh ⟨g, hm⟩
    obtain ⟨s', t, run, res, found, le⟩ := guessSearchAt_sim o A m g s hl hh hm
    refine ⟨s', t, run, ?_, fun h => found h, le⟩
    rcases res with h | h
    · exact Or.inl h
    · exact Or.inr fun g' hm' => by rw [← Matches.ext hm hm']; exact h
  | succ k ih =>
    intro hk s hl hh ⟨g₀, hm₀⟩
    have hbody : ∀ x ∈ Enum.items (Option (V × V)), ∀ s₁ : Store (GCell V I b a),
        GuessLoaded V I b a A s₁ → (∀ z, GuessFixed V I b a (k+1) z → s₁ z = s z) →
        s₁ (hitCell V I b a) = false →
        (∀ y ∈ Enum.items (Option (V × V)), s₁ (repCell V I b a ⟨k, hk⟩ y) = decide (y = x)) →
        ∃ s' t, Runs (typeLevels V I b a o m k (Nat.le_of_succ_le hk)) s₁ s' t ∧
          (s' (hitCell V I b a) = true ∨
            ∀ g, Matches V I b a s (k+1) g → g.2.2 ⟨k, hk⟩ = x → Rejected A a m g) ∧
          (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
          t ≤ typesTime (Fintype.card V) a b m k := by
      intro x _ s₁ hL keep hh₁ hcur
      obtain ⟨s₂, t, run, res, found, le⟩ :=
        ih (Nat.le_of_succ_le hk) s₁ hL hh₁
          ⟨withRep g₀ ⟨k, hk⟩ x, Matches.put hk hm₀ keep (fun t => hcur t (Enum.full t))⟩
      refine ⟨s₂, t, run, ?_, found, le⟩
      rcases res with h | h
      · exact Or.inl h
      · refine Or.inr fun g hg hx => ?_
        have := h _ (Matches.put hk hg keep (fun t => hcur t (Enum.full t)))
        rw [← hx, withRep_self] at this
        exact this
    obtain ⟨s', u, run, res, found, _, _, _, le⟩ :=
      Level.wrap_sim (repsLevel V I b a ⟨k, hk⟩) (hitCell V I b a)
        (typeLevels V I b a o m k (Nat.le_of_succ_le hk)) (Enum.items (Option (V × V)))
        (repsLevel_apart o m ⟨k, hk⟩) (Fintype.card (Option (V × V))) Emit.Enum.count.le
        (Keep := GuessFixed V I b a (k+1))
        (fun _ hz => ⟨repsLevel_fixed hz,
          fun hw => (GuessFixed.not_written (Nat.le_succ k) hz) (typeLevels_writes o m k _ _ hw),
          fun e => (GuessFixed.not_hit hz) e⟩)
        (Base := GuessLoaded V I b a A)
        (fun s₁ s₂ h hL => GuessLoaded.congr (fun z hz => h z
          (fun hc => (reps_quiet hc).1 hz)
          (fun hw => typeLevels_dataFree o m k _ hw hz)
          (fun e => (hit_not e).1 hz)) hL)
        (Q := fun x => ∀ g, Matches V I b a s (k+1) g → g.2.2 ⟨k, hk⟩ = x → Rejected A a m g)
        (W := fun s' => ∃ S, GuessFound V I b a m A S s') (T := typesTime (Fintype.card V) a b m k)
        (fun s₁ s₂ h ⟨S, hf⟩ => ⟨S, GuessFound.congr (fun z hz =>
          h z (fun hr => answer_not_cells (fun z' hz' => (reps_quiet hz').2.1) hz
            (Level.rest_subset _ _ hr))) hf⟩)
        hl hh hbody
    refine ⟨s', u, run, ?_, found, ?_⟩
    · rcases res with h | h
      · exact Or.inl h
      · exact Or.inr fun g hg => h (g.2.2 ⟨k, hk⟩) (Enum.full _) g hg rfl
    · rw [show (Enum.items (Option (V × V))).length = Fintype.card V * Fintype.card V + 1 by
        rw [Emit.Enum.count]; simp] at le
      exact le

/-- The second-label level around the levels of the types: from a store with a clear
hit cell whose anchor cells hold an anchor column, the command stops with the hit
cell and the found core, or has rejected every guess with that anchor column. -/
theorem secondRun_sim (o : Emit.Order V) (A : Instance V I b) (m : ℕ) (s : Store (GCell V I b a))
    (hl : GuessLoaded V I b a A s) (hh : s (hitCell V I b a) = false)
    (he : ∃ g : Typed.Guess V a, ∀ v, s (anchorCell V I b a v) = guessBits g (.anchor v)) :
    ∃ s' t, Runs (secondRun V I b a o m) s s' t ∧
      (s' (hitCell V I b a) = true ∨
        ∀ g : Typed.Guess V a, (∀ v, s (anchorCell V I b a v) = guessBits g (.anchor v)) →
          Rejected A a m g) ∧
      (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
      t ≤ levelTime (Fintype.card V) (typesTime (Fintype.card V) a b m a) := by
  have hbody : ∀ x ∈ Enum.items V, ∀ s₁ : Store (GCell V I b a), GuessLoaded V I b a A s₁ →
      (∀ z, Anchored V I b a z → s₁ z = s z) → s₁ (hitCell V I b a) = false →
      (∀ y ∈ Enum.items V, s₁ (secondCell V I b a y) = decide (y = x)) →
      ∃ s' t, Runs (typeLevels V I b a o m a le_rfl) s₁ s' t ∧
        (s' (hitCell V I b a) = true ∨
          ∀ g : Typed.Guess V a, (∀ v, s (anchorCell V I b a v) = guessBits g (.anchor v)) →
            g.2.1 = x → Rejected A a m g) ∧
        (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
        t ≤ typesTime (Fintype.card V) a b m a := by
    intro x _ s₁ hL keep hh₁ hcur
    obtain ⟨g₀, hg₀⟩ := he
    obtain ⟨s₂, t, run, res, found, le⟩ :=
      typeLevels_sim o A m a le_rfl s₁ hL hh₁
        ⟨withSecond g₀ x, Matches.second keep hg₀ (fun v => hcur v (Enum.full v))⟩
    refine ⟨s₂, t, run, ?_, found, le⟩
    rcases res with h | h
    · exact Or.inl h
    · refine Or.inr fun g hg hx => ?_
      have := h _ (Matches.second keep hg (fun v => hcur v (Enum.full v)))
      rw [← hx, withSecond_self g rfl] at this
      exact this
  obtain ⟨s', u, run, res, found, _, _, _, le⟩ :=
    Level.wrap_sim (secondLevel V I b a) (hitCell V I b a) (typeLevels V I b a o m a le_rfl)
      (Enum.items V) (secondLevel_apart o m) (Fintype.card V) Emit.Enum.count.le
      (Keep := Anchored V I b a)
      (fun _ hz => ⟨secondLevel_anchored hz,
        fun hw => (Anchored.not_written hz) (typeLevels_writes o m a le_rfl _ hw),
        fun e => (GuessFixed.not_hit hz) e⟩)
      (Base := GuessLoaded V I b a A)
      (fun s₁ s₂ h hL => GuessLoaded.congr (fun z hz => h z
        (fun hc => (second_quiet hc).1 hz)
        (fun hw => typeLevels_dataFree o m a le_rfl hw hz)
        (fun e => (hit_not e).1 hz)) hL)
      (Q := fun x => ∀ g : Typed.Guess V a,
        (∀ v, s (anchorCell V I b a v) = guessBits g (.anchor v)) → g.2.1 = x → Rejected A a m g)
      (W := fun s' => ∃ S, GuessFound V I b a m A S s') (T := typesTime (Fintype.card V) a b m a)
      (fun s₁ s₂ h ⟨S, hf⟩ => ⟨S, GuessFound.congr (fun z hz =>
        h z (fun hr => answer_not_cells (fun z' hz' => (second_quiet hz').2.1) hz
          (Level.rest_subset _ _ hr))) hf⟩)
      hl hh hbody
  refine ⟨s', u, run, ?_, found, ?_⟩
  · rcases res with h | h
    · exact Or.inl h
    · exact Or.inr fun g hg => h g.2.1 (Enum.full _) g hg rfl
  · rw [Emit.Enum.count] at le
    exact le

/-- The guess search: from any store with a clear zero cell, the data and a clear hit
cell, the command stops with the hit cell and the found core, or has rejected every
guess, which is when the abstract guess search fails. -/
theorem guessSearchCmd_sim (o : Emit.Order V) (A : Instance V I b) (m : ℕ) (s : Store (GCell V I b a))
    (hl : GuessLoaded V I b a A s) (hh : s (hitCell V I b a) = false) :
    ∃ s' t, Runs (guessSearchCmd V I b a o m) s s' t ∧
      (s' (hitCell V I b a) = true ∨ ∀ g, Rejected A a m g) ∧
      (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
      t ≤ guessTime (Fintype.card V) a b m := by
  have hbody : ∀ x ∈ Enum.items V, ∀ s₁ : Store (GCell V I b a), GuessLoaded V I b a A s₁ →
      (∀ z, False → s₁ z = s z) → s₁ (hitCell V I b a) = false →
      (∀ y ∈ Enum.items V, s₁ (anchorCell V I b a y) = decide (y = x)) →
      ∃ s' t, Runs (secondRun V I b a o m) s₁ s' t ∧
        (s' (hitCell V I b a) = true ∨ ∀ g : Typed.Guess V a, g.1 = x → Rejected A a m g) ∧
        (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
        t ≤ levelTime (Fintype.card V) (typesTime (Fintype.card V) a b m a) := by
    intro x _ s₁ hL _ hh₁ hcur
    obtain ⟨s₂, t, run, res, found, le⟩ :=
      secondRun_sim o A m s₁ hL hh₁ (Matches.anchored (fun v => hcur v (Enum.full v)))
    refine ⟨s₂, t, run, ?_, found, le⟩
    rcases res with h | h
    · exact Or.inl h
    · refine Or.inr fun g hg => ?_
      exact h g (fun v => (hcur v (Enum.full v)).trans (decide_anchorBits g x v hg))
  obtain ⟨s', u, run, res, found, _, _, _, le⟩ :=
    Level.wrap_sim (anchorLevel V I b a) (hitCell V I b a) (secondRun V I b a o m) (Enum.items V)
      (anchorLevel_apart o m) (Fintype.card V) Emit.Enum.count.le
      (Keep := fun _ : GCell V I b a => False) (fun _ hz => hz.elim)
      (Base := GuessLoaded V I b a A)
      (fun s₁ s₂ h hL => GuessLoaded.congr (fun z hz => h z
        (fun hc => (anchor_quiet hc).1 hz)
        (fun hw => secondRun_dataFree o m hw hz)
        (fun e => (hit_not e).1 hz)) hL)
      (Q := fun x => ∀ g : Typed.Guess V a, g.1 = x → Rejected A a m g)
      (W := fun s' => ∃ S, GuessFound V I b a m A S s')
      (T := levelTime (Fintype.card V) (typesTime (Fintype.card V) a b m a))
      (fun s₁ s₂ h ⟨S, hf⟩ => ⟨S, GuessFound.congr (fun z hz =>
        h z (fun hr => answer_not_cells (fun z' hz' => (anchor_quiet hz').2.1) hz
          (Level.rest_subset _ _ hr))) hf⟩)
      hl hh hbody
  refine ⟨s', u, run, ?_, found, ?_⟩
  · rcases res with h | h
    · exact Or.inl h
    · exact Or.inr fun g => h g.1 (Enum.full _) g rfl
  · rw [Emit.Enum.count] at le
    exact le

/-- The guess search on cells fails exactly when the abstract guess search fails. -/
theorem guessSearchCmd_run (o : Emit.Order V) (A : Instance V I b) (m : ℕ) (s : Store (GCell V I b a))
    (hl : GuessLoaded V I b a A s) (hh : s (hitCell V I b a) = false) :
    ∃ s' u, Runs (guessSearchCmd V I b a o m) s s' u ∧
      (s' (hitCell V I b a) = false → Typed.guessSearch A.w a m = none) ∧
      (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
      u ≤ guessTime (Fintype.card V) a b m := by
  obtain ⟨s', t, run, res, found, le⟩ := guessSearchCmd_sim o A m s hl hh
  refine ⟨s', t, run, ?_, fun h => found h, le⟩
  intro h
  rcases res with h' | h'
  · rw [h'] at h
    exact Bool.noConfusion h
  · rw [Typed.guessSearch, List.findSome?_eq_none_iff]
    intro g _
    exact h' g

/-- Where the guess search is the recognizer, the cell search decides exactly: it
fails exactly when the abstract recognizer fails, which is when no typed core lies
within the deletion budget. -/
theorem guessSearchCmd_decides (o : Emit.Order V) (A : Instance V I b) (m : ℕ)
    (hnm : 2*a + m < Fintype.card V) (s : Store (GCell V I b a)) (hl : GuessLoaded V I b a A s)
    (hh : s (hitCell V I b a) = false) :
    ∃ s' u, Runs (guessSearchCmd V I b a o m) s s' u ∧
      (s' (hitCell V I b a) = false ↔ Typed.recognizeCore A.w a m = none) ∧
      (s' (hitCell V I b a) = true → ∃ S, GuessFound V I b a m A S s') ∧
      u ≤ guessTime (Fintype.card V) a b m := by
  obtain ⟨s', t, run, res, found, le⟩ := guessSearchCmd_sim o A m s hl hh
  refine ⟨s', t, run, ?_, fun h => found h, le⟩
  constructor
  · intro h
    rcases res with h' | h'
    · rw [h'] at h
      exact Bool.noConfusion h
    · refine (Typed.core_failure (w := A.w) (a := a) (m := m)).mpr fun ⟨U, hc, core⟩ => ?_
      obtain ⟨g, ok⟩ := Typed.consistent_of_core (w := A.w) core (by omega)
      exact (ATSPCore.rejected (Typed.conflict_spec g)).mp (h' g) ⟨U, subset_univ _, by simpa using hc, ok⟩
  · intro h
    cases hf : s' (hitCell V I b a) with
    | false => rfl
    | true =>
        obtain ⟨S, FS⟩ := found hf
        exact ((Typed.core_failure (w := A.w) (a := a) (m := m)).mp h ⟨S, FS.size, FS.core⟩).elim

end Simulation

/-! ### Code and cells -/

section Size
variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] {b a : ℕ}

omit [DecidableEq V] in
/-- The length of the list of each type's level. -/
lemma reps_count : (Enum.items (Option (V × V))).length = Fintype.card V * Fintype.card V + 1 := by
  rw [Emit.Enum.count]
  simp

/-- The gate bound of the generated guess oracle for `a` types and width `b`. -/
abbrev guessGates (n a b : ℕ) := gOracleCost n (guessCost n a b)

/-- The code of the search body. -/
theorem guessSearchAt_size (o : Emit.Order V) (m : ℕ) :
    (guessSearchAt V I b a o m).size ≤ guessSearchCode (Fintype.card V) (guessGates (Fintype.card V) a b) := by
  have h : (searchCmd o (guessNet V I b a) (min m (Fintype.card V))).size ≤
      (min m (Fintype.card V) + 1) * (2*guessGates (Fintype.card V) a b + 24*Fintype.card V + 43) +
        2*Fintype.card V + 4 := ((cell_guess (V := V) (I := I) b a).2 o m).1
  have mul_le : (min m (Fintype.card V) + 1) * (2*guessGates (Fintype.card V) a b + 24*Fintype.card V + 43) ≤
      (Fintype.card V+1) * (2*guessGates (Fintype.card V) a b + 24*Fintype.card V + 43) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (searchCmd o (guessNet V I b a) (min m (Fintype.card V))).size ≤
      (Fintype.card V+1) * (2*guessGates (Fintype.card V) a b + 24*Fintype.card V + 43) + 2*Fintype.card V + 4 :=
    le_trans h (by have := Nat.add_le_add_right mul_le (2*Fintype.card V); omega)
  rw [guessSearchAt, Cmd.size, size_rename]
  simp only [Cmd.size]
  unfold guessSearchCode
  omega

/-- The code of the levels of the types below the `k`-th one. -/
theorem typeLevels_size (o : Emit.Order V) (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    (typeLevels V I b a o m k hk).size ≤ typesCode (Fintype.card V) (guessGates (Fintype.card V) a b) k
  | 0, _ => guessSearchAt_size o m
  | k+1, hk => by
      show (Level.run (repsLevel V I b a ⟨k, hk⟩) (Fintype.card (Option (V × V)))
        (Enum.items (Option (V × V))) (hitCell V I b a) (typeLevels V I b a o m k (Nat.le_of_succ_le hk))).size ≤ _
      rw [Level.run_size (A := GCell V I b a) (α := Option (V × V)), reps_count]
      have h := typeLevels_size o m k (Nat.le_of_succ_le hk)
      unfold typesCode
      omega


/-- The code of the levels of the types and of the second label. -/
theorem secondRun_size (o : Emit.Order V) (m : ℕ) :
    (secondRun V I b a o m).size ≤
      typesCode (Fintype.card V) (guessGates (Fintype.card V) a b) a + 12*Fintype.card V + 23 := by
  have h : (typeLevels V I b a o m a le_rfl).size ≤
      typesCode (Fintype.card V) (guessGates (Fintype.card V) a b) a := typeLevels_size o m a le_rfl
  calc (secondRun V I b a o m).size
      = (typeLevels V I b a o m a le_rfl).size + 12 * (Enum.items V).length + 23 :=
        Level.run_size _ _ _ _ _
    _ = (typeLevels V I b a o m a le_rfl).size + 12 * Fintype.card V + 23 := by
        rw [Emit.Enum.count (I := V)]
    _ ≤ typesCode (Fintype.card V) (guessGates (Fintype.card V) a b) a + 12*Fintype.card V + 23 := by
        omega

/-- The code of the guess search: linear in the label count and in the code of one
search, with one copy of the search per guess component. -/
theorem guessSearchCmd_size (o : Emit.Order V) (m : ℕ) :
    (guessSearchCmd V I b a o m).size ≤ guessCmdCode (Fintype.card V) (guessGates (Fintype.card V) a b) a := by
  have e := Level.run_size (L := anchorLevel V I b a) (k := Fintype.card V) (l := Enum.items V)
    (hit := hitCell V I b a) (body := secondRun V I b a o m)
  have ec := Emit.Enum.count (I := V)
  have h : (secondRun V I b a o m).size ≤
      typesCode (Fintype.card V) (guessGates (Fintype.card V) a b) a + 12*Fintype.card V + 23 :=
    secondRun_size o m
  unfold guessSearchCmd guessCmdCode
  simp only [e, ec]
  omega

/-- The cells a command mentions besides the inputs. -/
def gWork (V I : Type) (b a : ℕ) (p : Cmd (GCell V I b a)) : Finset (GCell V I b a) :=
  p.cells.filter fun z => ∀ i, z ≠ Sum.inl (.input i)

/-- The cells the guess search may mention besides the inputs: those of the search with
`g` registers and `d` frames, and the scratch of the levels. -/
def GAllowed (V I : Type) (b a g d : ℕ) : GCell V I b a → Prop
  | .inl z => Allowed g d z
  | .inr _ => True

/-- The scratch of the levels: the pending cells, which mirror the guess's cells, the
flags and the hit cell. -/
def guessAuxPlace (V I : Type) (b a : ℕ) :
    (V ⊕ V ⊕ Fin a × Option (V × V)) ⊕ (Fin 4 ⊕ Fin a × Bool) ⊕ Unit → GCell V I b a
  | .inl (.inl v) => .inr (.waitAnchor v)
  | .inl (.inr (.inl v)) => .inr (.waitSecond v)
  | .inl (.inr (.inr (i, t))) => .inr (.waitReps i t)
  | .inr (.inl (.inl i)) =>
      match i with
      | 0 => .inr .seenAnchor
      | 1 => .inr .goAnchor
      | 2 => .inr .seenSecond
      | _ => .inr .goSecond
  | .inr (.inl (.inr (i, false))) => .inr (.seenReps i)
  | .inr (.inl (.inr (i, true))) => .inr (.goReps i)
  | .inr (.inr _) => .inr .hit

/-- The cells of the search, and the scratch of the levels. -/
def gRoom (V I : Type) [Fintype V] [DecidableEq V] [DecidableEq I] (b a g d : ℕ) : Finset (GCell V I b a) :=
  (room g d : Finset (Slot (Address V I b ⊕ GuessSlot V a) V)).image Sum.inl ∪
    univ.image (guessAuxPlace V I b a)

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- Every cell of the anchor level is allowed. -/
lemma anchor_allowed {l : List V} {g d : ℕ} {z : GCell V I b a}
    (h : z ∈ (anchorLevel V I b a).cells l) : GAllowed V I b a g d z := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;> subst e <;> trivial

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- Every cell of the second-label level is allowed. -/
lemma second_allowed {l : List V} {g d : ℕ} {z : GCell V I b a}
    (h : z ∈ (secondLevel V I b a).cells l) : GAllowed V I b a g d z := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;> subst e <;> trivial

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- Every cell of the level of a type is allowed. -/
lemma reps_allowed {i : Fin a} {l : List (Option (V × V))} {g d : ℕ} {z : GCell V I b a}
    (h : z ∈ (repsLevel V I b a i).cells l) : GAllowed V I b a g d z := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;> subst e <;> trivial

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The allowed cells of a smaller search are allowed for a larger one. -/
lemma Allowed.mono {X : Type} {V : Type} {g g' d d' : ℕ} {z : Slot X V} (h : Allowed g d z)
    (hg : g ≤ g') (hd : d ≤ d') : Allowed g' d' z := by
  cases z <;> simp only [Allowed] at h ⊢ <;> omega

/-- The search body mentions only allowed cells. -/
lemma guessSearchAt_uses (o : Emit.Order V) (m : ℕ) {g d : ℕ}
    (hg : (guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) :
    (guessSearchAt V I b a o m).Uses (GAllowed V I b a g d) := by
  have u : (searchCmd o (guessNet V I b a) (min m (Fintype.card V))).Uses
      (fun z => GAllowed V I b a g d (Sum.inl z)) := by
    have base : (searchCmd o (guessNet V I b a) (min m (Fintype.card V))).Uses
        (Allowed (guessNet V I b a).ops.length (min m (Fintype.card V))) :=
      ⟨⟨trivial, trivial, trivial⟩,
        ⟨by simp [uses_each, put, Cmd.Uses, Allowed], level_uses o _ _⟩⟩
    exact base.mono fun z hz => Allowed.mono hz hg hd
  exact ⟨uses_rename u, trivial, trivial, trivial⟩

/-- The levels of the types below the `k`-th one mention only allowed cells. -/
theorem typeLevels_uses (o : Emit.Order V) (m : ℕ) {g d : ℕ}
    (hg : (guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) : ∀ (k : ℕ) (hk : k ≤ a),
    (typeLevels V I b a o m k hk).Uses (GAllowed V I b a g d)
  | 0, _ => guessSearchAt_uses o m hg hd
  | k+1, hk => by
      show (Level.run (repsLevel V I b a ⟨k, hk⟩) (Fintype.card (Option (V × V)))
        (Enum.items (Option (V × V))) (hitCell V I b a) (typeLevels V I b a o m k (Nat.le_of_succ_le hk))).Uses _
      exact Level.run_uses _ _ _ _ _ (fun z hz => reps_allowed hz) trivial (typeLevels_uses o m hg hd k _)

/-- The levels of the types and of the second label mention only allowed cells. -/
theorem secondRun_uses (o : Emit.Order V) (m : ℕ) {g d : ℕ}
    (hg : (guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) :
    (secondRun V I b a o m).Uses (GAllowed V I b a g d) := by
  show (Level.run (secondLevel V I b a) (Fintype.card V) (Enum.items V) (hitCell V I b a)
    (typeLevels V I b a o m a le_rfl)).Uses _
  exact Level.run_uses _ _ _ _ _ (fun z hz => second_allowed hz) trivial (typeLevels_uses o m hg hd a le_rfl)

/-- The guess search mentions only allowed cells. -/
theorem guessSearchCmd_uses (o : Emit.Order V) (m : ℕ) {g d : ℕ}
    (hg : (guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) :
    (guessSearchCmd V I b a o m).Uses (GAllowed V I b a g d) := by
  show (Level.run (anchorLevel V I b a) (Fintype.card V) (Enum.items V) (hitCell V I b a)
    (secondRun V I b a o m)).Uses _
  exact Level.run_uses _ _ _ _ _ (fun z hz => anchor_allowed hz) trivial (secondRun_uses o m hg hd)

omit [Fintype I] [Enum V] [Enum I] in
/-- Every allowed cell other than an input lies in the room. -/
lemma mem_gRoom {g d : ℕ} {z : GCell V I b a} (h : GAllowed V I b a g d z)
    (hz : ∀ i, z ≠ Sum.inl (.input i)) : z ∈ gRoom V I b a g d := by
  rcases z with z | z
  · exact mem_union_left _ (mem_image_of_mem _ (mem_room h (fun i e => hz i (congrArg Sum.inl e))))
  · refine mem_union_right _ (mem_image.mpr ?_)
    cases z with
    | waitAnchor v => exact ⟨.inl (.inl v), mem_univ _, rfl⟩
    | seenAnchor => exact ⟨.inr (.inl (.inl 0)), mem_univ _, rfl⟩
    | goAnchor => exact ⟨.inr (.inl (.inl 1)), mem_univ _, rfl⟩
    | waitSecond v => exact ⟨.inl (.inr (.inl v)), mem_univ _, rfl⟩
    | seenSecond => exact ⟨.inr (.inl (.inl 2)), mem_univ _, rfl⟩
    | goSecond => exact ⟨.inr (.inl (.inl 3)), mem_univ _, rfl⟩
    | waitReps i t => exact ⟨.inl (.inr (.inr (i, t))), mem_univ _, rfl⟩
    | seenReps i => exact ⟨.inr (.inl (.inr (i, false))), mem_univ _, rfl⟩
    | goReps i => exact ⟨.inr (.inl (.inr (i, true))), mem_univ _, rfl⟩
    | hit => exact ⟨.inr (.inr ()), mem_univ _, rfl⟩

omit [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The scratch of the levels: as many pending cells as the guess has cells, four flags
of the label levels, two per type, and the hit cell. -/
lemma card_auxIndex :
    Fintype.card ((V ⊕ V ⊕ Fin a × Option (V × V)) ⊕ (Fin 4 ⊕ Fin a × Bool) ⊕ Unit) =
      (2*Fintype.card V + a*(Fintype.card V * Fintype.card V + 1)) + 2*a + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
    Fintype.card_unit, Fintype.card_fin]
  ring

omit [Fintype I] [Enum V] [Enum I] in
/-- The room has the bound's size. -/
lemma card_gRoom (g d : ℕ) : (gRoom V I b a g d).card ≤ guessCells (Fintype.card V) g d a := by
  have h1 : ((room g d : Finset (Slot (Address V I b ⊕ GuessSlot V a) V)).image
      (Sum.inl : Slot (Address V I b ⊕ GuessSlot V a) V → GCell V I b a)).card ≤
      g + Fintype.card V + 2 + (d+1)*(5*Fintype.card V+4) :=
    card_image_le.trans (card_room (X := Address V I b ⊕ GuessSlot V a) (V := V) g d)
  have h2 : (univ.image (guessAuxPlace V I b a)).card ≤
      (2*Fintype.card V + a*(Fintype.card V * Fintype.card V + 1)) + 2*a + 5 := by
    refine le_trans card_image_le ?_
    rw [card_univ, card_auxIndex]
  have h3 : (gRoom V I b a g d).card ≤
      (g + Fintype.card V + 2 + (d+1)*(5*Fintype.card V+4)) +
        ((2*Fintype.card V + a*(Fintype.card V * Fintype.card V + 1)) + 2*a + 5) :=
    (card_union_le _ _).trans (Nat.add_le_add h1 h2)
  rw [guessCells]
  omega

/-- The guess search stores the registers, the shared cells and the frames of the search,
the pending cells of the levels, their flags and the hit cell, besides the inputs. -/
theorem guessSearchCmd_room (o : Emit.Order V) (m : ℕ) :
    (gWork V I b a (guessSearchCmd V I b a o m)).card ≤
      guessCells (Fintype.card V) (guessGates (Fintype.card V) a b) (min m (Fintype.card V)) a := by
  have uses : (guessSearchCmd V I b a o m).Uses
      (GAllowed V I b a (guessGates (Fintype.card V) a b) (min m (Fintype.card V))) :=
    guessSearchCmd_uses o m (guess_size (V := V) (I := I) b a) le_rfl
  refine (card_le_card fun z hz => ?_).trans (card_gRoom _ _)
  rw [gWork, mem_filter] at hz
  exact mem_gRoom (uses.cells z hz.1) hz.2

/-- The guess search with the generated guess oracle on cells: the code, the cells
besides the inputs, and the run from the data, which fails exactly when the abstract
guess search fails and otherwise carries a typed core within the deletion budget. -/
theorem cell_guessSearch (o : Emit.Order V) (m : ℕ) :
    let n := Fintype.card V
    let g := gOracleCost n (guessCost n a b)
    (guessNet V I b a).ops.length ≤ g ∧
    (guessSearchCmd V I b a o m).size ≤ guessCmdCode n g a ∧
    (gWork V I b a (guessSearchCmd V I b a o m)).card ≤ guessCells n g (min m n) a ∧
    ∀ (A : Instance V I b) (s : Store (GCell V I b a)), s (.inl .zero) = false →
      (∀ i, s (.inl (.input (.inl i))) = fields A i) → s (hitCell V I b a) = false →
      ∃ s' u, Runs (guessSearchCmd V I b a o m) s s' u ∧
        (s' (hitCell V I b a) = false → Typed.guessSearch A.w a m = none) ∧
        (s' (hitCell V I b a) = true → ∃ S, s' (.inl .found) = true ∧
          (∀ v, s' (.inl (.result v)) = vector S v) ∧ Typed.Core A.w a S ∧
          Fintype.card V ≤ S.card + m) ∧
        u ≤ guessTime n a b m := by
  refine ⟨guess_size (V := V) (I := I) b a, guessSearchCmd_size o m, guessSearchCmd_room o m,
    fun A s h0 hi hh => ?_⟩
  obtain ⟨s', u, run, hnone, hsome, le⟩ :=
    guessSearchCmd_run (V := V) (I := I) o A m s (GuessLoaded.mk h0 hi) hh
  refine ⟨s', u, run, hnone, fun h => ?_, le⟩
  obtain ⟨S, FS⟩ := hsome h
  exact ⟨S, FS.found, FS.result, FS.core, FS.size⟩

end Size

/-! ### The time in a closed form -/

section Closed

/-- Nesting `k` levels of factor `r+1`, each adding `c` to the body's cost before
multiplying, around `t`. -/
def nest (r c : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | k+1, t => (r+1) * (nest r c k t + c)

/-- Nesting is monotone in the body's cost. -/
lemma nest_mono (r c : ℕ) : ∀ {k t t' : ℕ}, t ≤ t' → nest r c k t ≤ nest r c k t'
  | 0, _, _, h => h
  | k+1, t, t', h => by
      simp only [nest]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (nest_mono r c h) _)

/-- Nesting `k` levels costs the `k`-th power of the factor on the body and `k`
overheads. -/
lemma nest_le (r c : ℕ) : ∀ k t, nest r c k t ≤ (r+1)^k * (t + k*c)
  | 0, t => by simp [nest]
  | k+1, t =>
      calc nest r c (k+1) t = (r+1) * (nest r c k t + c) := rfl
        _ ≤ (r+1) * ((r+1)^k * (t + k*c) + c) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (nest_le r c k t) _)
        _ ≤ (r+1) * ((r+1)^k * (t + k*c) + (r+1)^k * c) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))) _)
        _ = (r+1)^(k+1) * (t + (k+1)*c) := by rw [pow_succ]; ring

/-- A level costs its factor on the body and one overhead of `7r+8` inside the factor. -/
lemma levelTime_nest (r t : ℕ) : levelTime r t ≤ nest r (7*r+8) 1 t := by
  have e : (r+1) * (t + (7*r+8)) = (r+1) * (t + 5*r + 5) + (r+1) * (2*r+3) := by ring
  have h : 2*r + 3 ≤ (r+1) * (2*r+3) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [nest]
  unfold levelTime
  omega

/-- The levels of the types nest `k` levels of factor `n²+2` and overhead `7n²+15`
around the search of one guess. -/
lemma typesTime_nest (n a b m : ℕ) : ∀ k,
    typesTime n a b m k ≤ nest (n*n+1) (7*n*n+15) k (searchTime n a b m)
  | 0 => le_rfl
  | k+1 =>
      calc typesTime n a b m (k+1) = levelTime (n*n+1) (typesTime n a b m k) := rfl
        _ ≤ nest (n*n+1) (7*(n*n+1)+8) 1 (typesTime n a b m k) := levelTime_nest _ _
        _ = nest (n*n+1) (7*n*n+15) 1 (typesTime n a b m k) := by
            rw [show 7*(n*n+1)+8 = 7*n*n+15 from by ring]
        _ ≤ nest (n*n+1) (7*n*n+15) 1 (nest (n*n+1) (7*n*n+15) k (searchTime n a b m)) :=
          nest_mono _ _ (typesTime_nest n a b m k)
        _ = nest (n*n+1) (7*n*n+15) (k+1) (searchTime n a b m) := rfl

/-- The guess search costs the product of the level factors on the search of one
guess, and one overhead per level. -/
theorem guessTime_le (n a b m : ℕ) :
    guessTime n a b m ≤
      (n+1)^2 * (n*n+2)^a * (searchTime n a b m + (7*n*n+15)*a + 14*n + 16) := by
  have hpow : 1 ≤ (n*n+2)^a := Nat.one_le_pow _ _ (by omega)
  have h1 : levelTime n (typesTime n a b m a) ≤ nest n (7*n+8) 1 (typesTime n a b m a) :=
    levelTime_nest _ _
  have h2 : guessTime n a b m ≤ nest n (7*n+8) 2 (typesTime n a b m a) := by
    unfold guessTime
    calc levelTime n (levelTime n (typesTime n a b m a)) ≤
        nest n (7*n+8) 1 (levelTime n (typesTime n a b m a)) := levelTime_nest _ _
      _ ≤ nest n (7*n+8) 1 (nest n (7*n+8) 1 (typesTime n a b m a)) := nest_mono _ _ h1
      _ = nest n (7*n+8) 2 (typesTime n a b m a) := rfl
  have h3 : nest n (7*n+8) 2 (typesTime n a b m a) ≤ (n+1)^2 * (typesTime n a b m a + 2*(7*n+8)) :=
    nest_le _ _ _ _
  have h4 : typesTime n a b m a ≤ (n*n+2)^a * (searchTime n a b m + a*(7*n*n+15)) :=
    le_trans (typesTime_nest n a b m a) (nest_le _ _ _ _)
  have h5 : (n+1)^2 * (typesTime n a b m a + 2*(7*n+8)) ≤
      (n+1)^2 * ((n*n+2)^a * (searchTime n a b m + a*(7*n*n+15)) + 2*(7*n+8)) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right h4 _)
  have h6 : (n*n+2)^a * (searchTime n a b m + a*(7*n*n+15)) + 2*(7*n+8) ≤
      (n*n+2)^a * (searchTime n a b m + a*(7*n*n+15) + 2*(7*n+8)) := by
    have e : (n*n+2)^a * (searchTime n a b m + a*(7*n*n+15) + 2*(7*n+8)) =
        (n*n+2)^a * (searchTime n a b m + a*(7*n*n+15)) + (n*n+2)^a * (2*(7*n+8)) := by ring
    rw [e]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hpow) _
  have e : searchTime n a b m + a*(7*n*n+15) + 2*(7*n+8) =
      searchTime n a b m + (7*n*n+15)*a + 14*n + 16 := by ring
  rw [e] at h6
  have h7 : (n+1)^2 * (n*n+2)^a * (searchTime n a b m + (7*n*n+15)*a + 14*n + 16) =
      (n+1)^2 * ((n*n+2)^a * (searchTime n a b m + (7*n*n+15)*a + 14*n + 16)) := by ring
  rw [h7]
  exact le_trans (le_trans h2 h3) (le_trans h5 (Nat.mul_le_mul_left _ h6))

/-- With at least one label, the number of guesses is at most `(n+1)^(2a+2)`. -/
lemma count_le (n a : ℕ) (hn : 1 ≤ n) : (n+1)^2 * (n*n+2)^a ≤ (n+1)^(2*a+2) := by
  have sq : (n+1)*(n+1) = n*n + 2*n + 1 := by ring
  have h1 : (n*n+2)^a ≤ ((n+1)*(n+1))^a := by
    refine Nat.pow_le_pow_left ?_ a
    rw [sq]
    omega
  have h2 : (n+1)^(2*a+2) = (n+1)^2 * ((n+1)*(n+1))^a := by
    rw [show 2*a+2 = 2 + 2*a by omega, pow_add]
    congr 1
    rw [← pow_two, ← pow_mul]
  rw [h2]
  exact Nat.mul_le_mul_left _ h1

/-- With at least one label, the guess search takes at most the bound on the number of
guesses times the search of one guess with one overhead per level. -/
theorem guessTime_closed (n a b m : ℕ) (hn : 1 ≤ n) :
    guessTime n a b m ≤
      (n+1)^(2*a+2) * (searchTime n a b m + (7*n*n+15)*a + 14*n + 16) :=
  le_trans (guessTime_le n a b m) (Nat.mul_le_mul_right _ (count_le n a hn))

/-- The search of one guess in terms of its schedule: with at least one type, a conflict
has at most `a+1` labels, so the capped search has at most `(m+1)(a+1)^m` nodes of
`localTicks` ticks, each within `7n+7` machine steps. -/
lemma searchTime_le' (n a b m : ℕ) (ha : 1 ≤ a) : searchTime n a b m ≤
    (7*n+7) * ((min m n + 1) * (a+1)^(min m n) * localTicks n (guessGates n a b)) + n + 3 := by
  unfold searchTime time
  rw [show a - 1 + 2 = a + 1 by omega]

/-- With at least one label and one type, the guess search takes at most the bound on the
number of guesses times the steps of one guess's search and one overhead per level. -/
theorem guessTime_nodes (n a b m : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    guessTime n a b m ≤ (n+1)^(2*a+2) *
      ((7*n+7) * ((min m n + 1) * (a+1)^(min m n) * localTicks n (guessGates n a b)) +
        (7*n*n+15)*a + 15*n + 19) := by
  have h2 := searchTime_le' n a b m ha
  generalize hS : searchTime n a b m = S at h2 ⊢
  generalize hT : (7*n+7) * ((min m n + 1) * (a+1)^(min m n) * localTicks n (guessGates n a b)) = T at h2 ⊢
  have h4 := guessTime_closed n a b m hn
  rw [hS] at h4
  exact h4.trans (Nat.mul_le_mul_left _ (by omega))

end Closed

end ATSPCore.Cells
