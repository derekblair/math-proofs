import MathProofs.ATSPCore.TypedSmallGates
import MathProofs.ATSPCore.CellSearch
import MathProofs.ATSPCore.CellEnumerate
import MathProofs.ATSPCore.CellRename

/-! The enumeration of small targets on cells. One enumeration level per
position and one per type, the position outermost: the cursor of each level is
the candidate program's input cells for that component, so the innermost body
reads the current candidate where it lies, and the levels enumerate the
candidates as a mixed-radix product with code and cells linear in each factor.
The body runs the candidate program once: the result cells receive the
candidate's set, and the hit cell is raised when the positions are distinct
and the set is clear, which stops every level. Otherwise every candidate has
been rejected, which is exactly when the abstract exact-size enumeration fails. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit Emit
open scoped Classical

/-- The scratch cells of the small search besides the candidate program's cells:
the pending cells and the two flags of each position's level and of each type's
level, and the hit cell. -/
inductive SmallAux (V : Type) (k a : ℕ)
  | waitPos (i : Fin k) (v : V)
  | seenPos (i : Fin k)
  | goPos (i : Fin k)
  | waitTy (i : Fin k) (t : Fin a)
  | seenTy (i : Fin k)
  | goTy (i : Fin k)
  | distinct
  | clear
  | hit

/-- The store of the small search: the cells of the candidate program and the scratch. -/
abbrev SCell (V I : Type) (b k a : ℕ) := Slot (CandPin V I b k a) V ⊕ SmallAux V k a

set_option synthInstance.maxSize 256

/-! ### The command -/

section Commands
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] (b k a : ℕ)

/-- The position cells of the `i`-th position: the cursor of its level. -/
def smallPosCell (V I : Type) (b k a : ℕ) (i : Fin k) (v : V) : SCell V I b k a :=
  .inl (.input (.inr (.inl (i, v))))

/-- The type cells of the `i`-th position: the cursor of the level of its type. -/
def smallTyCell (V I : Type) (b k a : ℕ) (i : Fin k) (t : Fin a) : SCell V I b k a :=
  .inl (.input (.inr (.inr (i, t))))

/-- The hit cell. -/
def smallHit (V I : Type) (b k a : ℕ) : SCell V I b k a := .inr .hit

/-- The distinctness flag of the candidate program. -/
def smallDistinct (V I : Type) (b k a : ℕ) : SCell V I b k a := .inr .distinct

/-- The cleanness flag of the candidate program. -/
def smallClear (V I : Type) (b k a : ℕ) : SCell V I b k a := .inr .clear

/-- The level of the `i`-th position. -/
def smallPosLevel (V I : Type) (b k a : ℕ) (i : Fin k) : Level (SCell V I b k a) V :=
  ⟨fun v => .inr (.waitPos i v), smallPosCell V I b k a i, .inr (.seenPos i), .inr (.goPos i)⟩

/-- The level of the type of the `i`-th position. -/
def smallTyLevel (V I : Type) (b k a : ℕ) (i : Fin k) : Level (SCell V I b k a) (Fin a) :=
  ⟨fun t => .inr (.waitTy i t), smallTyCell V I b k a i, .inr (.seenTy i), .inr (.goTy i)⟩

/-- The input cells of the candidate program. -/
def smallIn (V I : Type) (b k a : ℕ) : CandPin V I b k a → SCell V I b k a
  | .inl i => .inl (.input (.inl i))
  | .inr (.inl (i, v)) => smallPosCell V I b k a i v
  | .inr (.inr (i, t)) => smallTyCell V I b k a i t

/-- The outputs of the candidate program, one per label for the set and the two flags. -/
def smallOuts (V : Type) [Fintype V] [Enum V] : List (CandOut V) :=
  (Enum.items V).map Sum.inl ++ [.inr (.inl ()), .inr (.inr ())]

/-- The cells the outputs go to: the result cells and the two flag cells. -/
def smallOutCell (V I : Type) (b k a : ℕ) : CandOut V → SCell V I b k a
  | .inl v => .inl (.result v)
  | .inr (.inl _) => .inr .distinct
  | .inr (.inr _) => .inr .clear

/-- The body: the candidate program once, its set on the result cells, then the hit
when the positions are distinct and the set is clear. -/
def smallBody (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b k a : ℕ) : Cmd (SCell V I b k a) :=
  .seq (netCmd (.inl .zero) (smallIn V I b k a) (fun t => .inl (.tape t)) (candNet V I b k a)
      (smallOuts V) (smallOutCell V I b k a))
    (.test (smallDistinct V I b k a)
      (.test (smallClear V I b k a) (put true (smallHit V I b k a)) .nop) .nop)

/-- The level of the type of the `i`-th position around a body. -/
def smallTyRun (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b k a : ℕ) (i : Fin k) (body : Cmd (SCell V I b k a)) : Cmd (SCell V I b k a) :=
  Level.run (smallTyLevel V I b k a i) (Fintype.card (Fin a)) (Enum.items (Fin a))
    (smallHit V I b k a) body

/-- The levels of the positions below the `j`-th one: the level of a position around
the level of its type, around the levels below it, the body innermost. -/
def smallLevels (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b k a : ℕ) : (j : ℕ) → j ≤ k → Cmd (SCell V I b k a)
  | 0, _ => smallBody V I b k a
  | j+1, hj => Level.run (smallPosLevel V I b k a ⟨j, hj⟩) (Fintype.card V) (Enum.items V)
      (smallHit V I b k a) (smallTyRun V I b k a ⟨j, hj⟩ (smallLevels V I b k a j (Nat.le_of_succ_le hj)))

/-- The enumeration of small targets on cells. -/
def smallSearchCmd (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (b k a : ℕ) : Cmd (SCell V I b k a) :=
  smallLevels V I b k a k le_rfl

/-- The steps of the body: the candidate program with its output copies, two tests
and the hit. -/
def smallBodyTime (n k a b : ℕ) : ℕ := candCost n k a b + n + 5

/-- The steps of the levels below the `j`-th position. -/
def smallLevelsTime : (n k a b j : ℕ) → ℕ
  | n, k, a, b, 0 => smallBodyTime n k a b
  | n, k, a, b, j+1 => levelTime n (levelTime a (smallLevelsTime n k a b j))

/-- The steps of the enumeration of small targets. -/
def smallTime (n k a b : ℕ) : ℕ := smallLevelsTime n k a b k

/-- The code of the body. -/
def smallBodyCode (n k a b : ℕ) : ℕ := 2 * candCost n k a b + 2 * n + 13

/-- The code of the levels below the `j`-th position. -/
def smallLevelsCode : (n k a b j : ℕ) → ℕ
  | n, k, a, b, 0 => smallBodyCode n k a b
  | n, k, a, b, j+1 => smallLevelsCode n k a b j + (12 * n + 23) + (12 * a + 23)

/-- The code of the enumeration of small targets. -/
def smallCode (n k a b : ℕ) : ℕ := smallLevelsCode n k a b k

/-- The cells besides the inputs: the registers, the zero cell, the result cells, the
two flags, the pending cells and the flags of the levels, and the hit cell. -/
def smallCells (n k a b : ℕ) : ℕ := candCost n k a b + n + 4 + k * (n + a + 4)

end Commands

/-! ### Cells -/

/-- The data cells hold the fields of the instance and the zero cell is clear. -/
structure SmallLoaded (V I : Type) (b k a : ℕ) (A : Instance V I b) (s : Store (SCell V I b k a)) :
    Prop where
  zero : s (.inl .zero) = false
  input : ∀ i, s (.inl (.input (.inl i))) = fields A i

/-- The cells `SmallLoaded` reads: the zero cell and the data. -/
def SmallData (V I : Type) (b k a : ℕ) : SCell V I b k a → Prop
  | .inl .zero => True
  | .inl (.input (.inl _)) => True
  | _ => False

/-- The cells of the answer: the hit cell and the result cells. -/
def SmallAnswer (V I : Type) (b k a : ℕ) : SCell V I b k a → Prop
  | .inr .hit => True
  | .inl (.result _) => True
  | _ => False

/-- The position a cell belongs to, for the position and type cells of a position and
the cells of its two levels; `none` for every other cell. -/
def smallIndex (V I : Type) (b k a : ℕ) : SCell V I b k a → Option (Fin k)
  | .inl (.input (.inr (.inl (i, _)))) => some i
  | .inl (.input (.inr (.inr (i, _)))) => some i
  | .inr (.waitPos i _) => some i
  | .inr (.seenPos i) => some i
  | .inr (.goPos i) => some i
  | .inr (.waitTy i _) => some i
  | .inr (.seenTy i) => some i
  | .inr (.goTy i) => some i
  | _ => none

/-- The cells that are written at every level: all but the zero cell and the data. -/
def SmallPlain (V I : Type) (b k a : ℕ) : SCell V I b k a → Prop
  | .inl .zero => False
  | .inl (.input (.inl _)) => False
  | _ => True

/-- The cells that the levels below the `j`-th position write: the plain cells, and
the cells of the positions below `j`. -/
def SmallWritten (V I : Type) (b k a j : ℕ) (z : SCell V I b k a) : Prop :=
  (smallIndex V I b k a z = none → SmallPlain V I b k a z) ∧
    ∀ i, smallIndex V I b k a z = some i → i.val < j

/-- A cell without an index that is plain is written at every level. -/
lemma smallWritten_plain {j : ℕ} {z : SCell V I b k a} (h₁ : smallIndex V I b k a z = none)
    (h₂ : SmallPlain V I b k a z) : SmallWritten V I b k a j z :=
  ⟨fun _ => h₂, fun i hi => absurd (hi.symm.trans h₁) (by simp)⟩

/-- A cell of a position below `j` is written at level `j`. -/
lemma smallWritten_indexed {j : ℕ} {i : Fin k} {z : SCell V I b k a} (h : smallIndex V I b k a z = some i)
    (hj : i.val < j) : SmallWritten V I b k a j z :=
  ⟨fun hn => absurd (hn.symm.trans h) (by simp), fun i' hi' => by
    have e : i = i' := Option.some.inj (h.symm.trans hi')
    rw [← e]
    exact hj⟩

/-- The cursor cells of the levels around those below the `j`-th position: the position
and type cells of the positions from `j` on. -/
inductive SmallFixed (V I : Type) (b k a j : ℕ) : SCell V I b k a → Prop
  | pos (i : Fin k) (v : V) : j ≤ i.val → SmallFixed V I b k a j (smallPosCell V I b k a i v)
  | ty (i : Fin k) (t : Fin a) : j ≤ i.val → SmallFixed V I b k a j (smallTyCell V I b k a i t)

/-- The cursor cells that the level of the `j`-th type leaves alone: the position cells
from `j` on and the type cells from `j+1` on. -/
inductive SmallKeep (V I : Type) (b k a j : ℕ) : SCell V I b k a → Prop
  | pos (i : Fin k) (v : V) : j ≤ i.val → SmallKeep V I b k a j (smallPosCell V I b k a i v)
  | ty (i : Fin k) (t : Fin a) : j+1 ≤ i.val → SmallKeep V I b k a j (smallTyCell V I b k a i t)

section Cells
variable {V I : Type} [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] {b k a : ℕ}

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells of the positions below `j` are among those below `j'`. -/
lemma SmallWritten.mono {j j' : ℕ} (h : j ≤ j') : ∀ z, SmallWritten V I b k a j z → SmallWritten V I b k a j' z := by
  intro z hz
  exact ⟨fun hn => hz.1 hn, fun i hi => Nat.lt_of_lt_of_le (hz.2 i hi) h⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A written cell is no data cell. -/
lemma small_written_not_data {j : ℕ} {z : SCell V I b k a} (h : SmallWritten V I b k a j z) :
    ¬ SmallData V I b k a z := by
  cases z with
  | inl z' =>
    cases z' with
    | zero => exact fun _ => h.1 rfl
    | input i =>
      cases i with
      | inl i' => exact fun _ => h.1 rfl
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
/-- The hit cell is no data cell. -/
lemma small_hit_not {z : SCell V I b k a} (e : z = smallHit V I b k a) :
    ¬ SmallData V I b k a z := by
  subst e
  exact fun h => h

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The distinctness flag and the cleanness flag are no answer cells. -/
lemma small_flags_not_answer {z : SCell V I b k a}
    (e : z = smallDistinct V I b k a ∨ z = smallClear V I b k a) : ¬ SmallAnswer V I b k a z := by
  rcases e with e | e <;> subst e <;> exact fun h => h

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A fixed cell is not the hit cell. -/
lemma SmallFixed.not_hit {j : ℕ} {z : SCell V I b k a} (h : SmallFixed V I b k a j z) :
    z ≠ smallHit V I b k a := by
  cases h <;> intro e <;> exact Sum.inl_ne_inr e

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A fixed cell of the levels around the positions from `j'` on is no written cell of
the positions below `j` when `j ≤ j'`. -/
lemma SmallFixed.not_written {j j' : ℕ} (hj : j ≤ j') {z : SCell V I b k a}
    (h : SmallFixed V I b k a j' z) : ¬ SmallWritten V I b k a j z := by
  cases h with
  | pos i v hi => intro w; have := w.2 i rfl; omega
  | ty i t hi => intro w; have := w.2 i rfl; omega

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A kept cell of the level of the `j`-th type is not the hit cell. -/
lemma SmallKeep.not_hit {j : ℕ} {z : SCell V I b k a} (h : SmallKeep V I b k a j z) :
    z ≠ smallHit V I b k a := by
  cases h <;> intro e <;> exact Sum.inl_ne_inr e

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A kept cell of the level of the `j`-th type is no written cell of the positions
below `j`. -/
lemma SmallKeep.not_written {j : ℕ} {z : SCell V I b k a} (h : SmallKeep V I b k a j z) :
    ¬ SmallWritten V I b k a j z := by
  cases h with
  | pos i v hi => intro w; have := w.2 i rfl; omega
  | ty i t hi => intro w; have := w.2 i rfl; omega
omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells of a position's level are no data cells, no answer cells and not the hit cell. -/
lemma smallPosLevel_quiet {i : Fin k} {l : List V} {z : SCell V I b k a}
    (h : z ∈ (smallPosLevel V I b k a i).cells l) :
    ¬ SmallData V I b k a z ∧ ¬ SmallAnswer V I b k a z ∧ z ≠ smallHit V I b k a := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;> subst e
  · exact ⟨fun h => h, fun h => h, by simp [smallPosLevel, smallHit]⟩
  · exact ⟨fun h => h, fun h => h, by simp [smallPosLevel, smallPosCell, smallHit]⟩
  · exact ⟨fun h => h, fun h => h, by simp [smallPosLevel, smallHit]⟩
  · exact ⟨fun h => h, fun h => h, by simp [smallPosLevel, smallHit]⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The cells of a type's level are no data cells, no answer cells and not the hit cell. -/
lemma smallTyLevel_quiet {i : Fin k} {l : List (Fin a)} {z : SCell V I b k a}
    (h : z ∈ (smallTyLevel V I b k a i).cells l) :
    ¬ SmallData V I b k a z ∧ ¬ SmallAnswer V I b k a z ∧ z ≠ smallHit V I b k a := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;> subst e
  · exact ⟨fun h => h, fun h => h, by simp [smallTyLevel, smallHit]⟩
  · exact ⟨fun h => h, fun h => h, by simp [smallTyLevel, smallTyCell, smallHit]⟩
  · exact ⟨fun h => h, fun h => h, by simp [smallTyLevel, smallHit]⟩
  · exact ⟨fun h => h, fun h => h, by simp [smallTyLevel, smallHit]⟩

omit [Fintype I] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A fixed cell of the levels around the positions from `j+1` on is no cell of the
level of the `j`-th position. -/
lemma SmallFixed.not_posLevel {j : ℕ} (hj : j + 1 ≤ k) {z : SCell V I b k a}
    (h : SmallFixed V I b k a (j+1) z) : z ∉ (smallPosLevel V I b k a ⟨j, hj⟩).cells (Enum.items V) := by
  intro hz
  rcases (Level.mem_cells_iff _ _ z).mp hz with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;> subst e
  · cases h
  · cases h with
    | pos i v hi => simp at hi
  · cases h
  · cases h

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A kept cell of the level of the `j`-th type is no cell of that level. -/
lemma SmallKeep.not_tyLevel {j : ℕ} (hj : j + 1 ≤ k) {z : SCell V I b k a}
    (h : SmallKeep V I b k a j z) : z ∉ (smallTyLevel V I b k a ⟨j, hj⟩).cells (Enum.items (Fin a)) := by
  intro hz
  rcases (Level.mem_cells_iff _ _ z).mp hz with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;> subst e
  · cases h
  · cases h with
    | ty i t hi => simp at hi
  · cases h
  · cases h

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- A fixed cell of the levels around the positions from `j+1` on is no cell of the
level of the `j`-th type. -/
lemma SmallFixed.not_tyLevel {j : ℕ} (hj : j + 1 ≤ k) {z : SCell V I b k a}
    (h : SmallFixed V I b k a (j+1) z) : z ∉ (smallTyLevel V I b k a ⟨j, hj⟩).cells (Enum.items (Fin a)) := by
  cases h with
  | pos i v hi => exact SmallKeep.not_tyLevel hj (SmallKeep.pos i v (by omega))
  | ty i t hi => exact SmallKeep.not_tyLevel hj (SmallKeep.ty i t hi)

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- `SmallLoaded` depends only on the data cells. -/
lemma SmallLoaded.congr {A : Instance V I b} {s s' : Store (SCell V I b k a)}
    (h : ∀ z, SmallData V I b k a z → s' z = s z) (hl : SmallLoaded V I b k a A s) :
    SmallLoaded V I b k a A s' :=
  ⟨(h (.inl .zero) trivial).trans hl.zero,
    fun i => (h (.inl (.input (.inl i))) trivial).trans (hl.input i)⟩

/-- The body writes only plain cells. -/
lemma smallBody_writes {z : SCell V I b k a} (hz : z ∈ (smallBody V I b k a).writes) :
    SmallWritten V I b k a 0 z := by
  have h₁ : z ∈ (netCmd (.inl .zero) (smallIn V I b k a) (fun t => .inl (.tape t)) (candNet V I b k a)
      (smallOuts V) (smallOutCell V I b k a)).writes ∪
      (({smallHit V I b k a} ∪ (∅ : Finset (SCell V I b k a))) ∪ ∅) := hz
  rcases Finset.mem_union.mp h₁ with h | h
  · rcases mem_writes_net h with (⟨t, ht, rfl⟩ | ⟨o, ho, rfl⟩)
    · exact smallWritten_plain rfl trivial
    · rcases o with (_ | _ | _) <;> exact smallWritten_plain rfl trivial
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · have e' : z = smallHit V I b k a := Finset.mem_singleton.mp h
        subst e'
        exact smallWritten_plain rfl trivial
      · exact absurd h (Finset.notMem_empty _)
    · exact absurd h (Finset.notMem_empty _)

end Cells


/-! ### The levels are apart from their bodies -/

section Apart
variable {V I : Type} [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] {b k a : ℕ}

/-- The level of the `i`-th type around a body writes only its own cells and the body's
writes. -/
theorem smallTyRun_writes (i : Fin k) (body : Cmd (SCell V I b k a)) {z : SCell V I b k a}
    (hz : z ∈ (smallTyRun V I b k a i body).writes) :
    z ∈ (smallTyLevel V I b k a i).cells (Enum.items (Fin a)) ∨ z ∈ body.writes := by
  rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ hz) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The levels below the `i`-th position write only the cells of the positions below it. -/
theorem smallLevels_writes : ∀ (j : ℕ) (hj : j ≤ k), ∀ z ∈ (smallLevels V I b k a j hj).writes,
    SmallWritten V I b k a j z
  | 0, _, z, hz => smallBody_writes hz
  | j+1, hj, z, hz => by
      have h₁ : z ∈ (Level.run (smallPosLevel V I b k a ⟨j, hj⟩) (Fintype.card V) (Enum.items V)
        (smallHit V I b k a) (smallTyRun V I b k a ⟨j, hj⟩ (smallLevels V I b k a j
          (Nat.le_of_succ_le hj)))).writes := hz
      rcases Finset.mem_union.mp (Level.run_writes _ _ _ _ _ h₁) with h | h
      · rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;>
          subst e <;> simp only [smallPosLevel] <;> exact smallWritten_indexed rfl (by simp)
      · rcases smallTyRun_writes ⟨j, hj⟩ (smallLevels V I b k a j (Nat.le_of_succ_le hj)) h with
          h' | h'
        · rcases (Level.mem_cells_iff _ _ z).mp h' with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;>
            subst e <;> simp only [smallTyLevel] <;> exact smallWritten_indexed rfl (by simp)
        · exact (smallLevels_writes j (Nat.le_of_succ_le hj) z h').mono (Nat.le_succ j)

/-- The levels below the `i`-th position never write a data cell. -/
lemma smallLevels_dataFree (j : ℕ) (hj : j ≤ k) {z : SCell V I b k a}
    (hz : z ∈ (smallLevels V I b k a j hj).writes) : ¬ SmallData V I b k a z :=
  small_written_not_data (smallLevels_writes j hj z hz)

/-- The level of the `i`-th type around the levels below `i` never writes a data cell. -/
lemma smallTyRun_dataFree (i : Fin k) (hj : i.val + 1 ≤ k) {z : SCell V I b k a}
    (hz : z ∈ (smallTyRun V I b k a i (smallLevels V I b k a i.val (Nat.le_of_succ_le hj))).writes) :
    ¬ SmallData V I b k a z := by
  rcases smallTyRun_writes i (smallLevels V I b k a i.val (Nat.le_of_succ_le hj)) hz with h | h
  · exact (smallTyLevel_quiet h).1
  · exact small_written_not_data (smallLevels_writes i.val _ z h)

/-- No cell the levels below the `i`-th position write is a cell of the level of its type. -/
lemma smallTyLevel_body (i : Fin k) {z : SCell V I b k a}
    (hz : z ∈ (smallLevels V I b k a i.val (Nat.le_of_succ_le i.isLt)).writes) (t : Fin a) :
    z ≠ Sum.inr (.waitTy i t) ∧ z ≠ smallTyCell V I b k a i t ∧
      z ≠ Sum.inr (SmallAux.seenTy i) ∧ z ≠ Sum.inr (SmallAux.goTy i) := by
  have ho := smallLevels_writes i.val (Nat.le_of_succ_le i.isLt) z hz
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
    exact absurd (ho.2 i rfl) (Nat.lt_irrefl _)

/-- No cell the level of the `i`-th type writes is a cell of the level of the position. -/
lemma smallTyRun_body (i : Fin k) (hj : i.val + 1 ≤ k) {z : SCell V I b k a}
    (hz : z ∈ (smallTyRun V I b k a i (smallLevels V I b k a i.val (Nat.le_of_succ_le hj))).writes)
    (v : V) :
    z ≠ Sum.inr (.waitPos i v) ∧ z ≠ smallPosCell V I b k a i v ∧
      z ≠ Sum.inr (SmallAux.seenPos i) ∧ z ≠ Sum.inr (SmallAux.goPos i) := by
  rcases smallTyRun_writes i (smallLevels V I b k a i.val (Nat.le_of_succ_le hj)) hz with h | h
  · rcases (Level.mem_cells_iff _ _ z).mp h with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;> subst e <;>
      simp [smallPosCell, smallTyLevel, smallTyCell]
  · have hw := smallLevels_writes i.val (Nat.le_of_succ_le hj) z h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
      exact absurd (hw.2 i rfl) (Nat.lt_irrefl _)

/-- The level of the `i`-th type is apart for the levels below it. -/
lemma smallTyLevel_apart (i : Fin k) (hj : i.val + 1 ≤ k) :
    (smallTyLevel V I b k a i).Apart (smallHit V I b k a)
      (smallLevels V I b k a i.val (Nat.le_of_succ_le hj)) (Enum.items (Fin a)) where
  nodup := Enum.nodup
  wait := fun t t' e => (SmallAux.waitTy.inj (Sum.inr.inj e)).2
  cur := fun t t' e => by
    have h : smallTyCell V I b k a i t = smallTyCell V I b k a i t' := e
    have h' : Sum.inr (i, t) = Sum.inr (i, t') := Sum.inr.inj (Slot.input.inj (Sum.inl.inj h))
    exact congrArg Prod.snd (Sum.inr.inj h')
  cross := fun t t' => by simp [smallTyLevel, smallTyCell]
  flags := fun t => ⟨by simp [smallTyLevel], by simp [smallTyLevel, smallTyCell], by simp [smallTyLevel],
    by simp [smallTyLevel, smallTyCell]⟩
  apart := by simp [smallTyLevel]
  hitCells := by simp [smallTyLevel, smallHit]
  fromHit := fun t => ⟨by simp [smallTyLevel, smallHit], by simp [smallTyLevel, smallHit, smallTyCell]⟩
  body := fun z hz t => smallTyLevel_body i hz t

/-- The level of the `i`-th position is apart for the level of its type around the levels
below it. -/
lemma smallPosLevel_apart (i : Fin k) (hj : i.val + 1 ≤ k) :
    (smallPosLevel V I b k a i).Apart (smallHit V I b k a)
      (smallTyRun V I b k a i (smallLevels V I b k a i.val (Nat.le_of_succ_le hj))) (Enum.items V) where
  nodup := Enum.nodup
  wait := fun v v' e => (SmallAux.waitPos.inj (Sum.inr.inj e)).2
  cur := fun v v' e => by
    have h : smallPosCell V I b k a i v = smallPosCell V I b k a i v' := e
    have h' : Sum.inl (i, v) = Sum.inl (i, v') := Sum.inr.inj (Slot.input.inj (Sum.inl.inj h))
    exact congrArg Prod.snd (Sum.inl.inj h')
  cross := fun v v' => by simp [smallPosLevel, smallPosCell]
  flags := fun v => ⟨by simp [smallPosLevel], by simp [smallPosLevel, smallPosCell], by simp [smallPosLevel],
    by simp [smallPosLevel, smallPosCell]⟩
  apart := by simp [smallPosLevel]
  hitCells := by simp [smallPosLevel, smallHit]
  fromHit := fun v => ⟨by simp [smallPosLevel, smallHit], by simp [smallPosLevel, smallHit, smallPosCell]⟩
  body := fun z hz v => smallTyRun_body i hj hz v

end Apart

/-! ### The simulation -/

section Simulation
variable {V I : Type} [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] {b k a : ℕ}

/-- The candidate `(pos, ty)` is rejected: its positions are not distinct, or its set is
not clear for its same-type relation. -/
def SmallRejected (A : Instance V I b) (pos : Fin k → V) (ty : Fin k → Fin a) : Prop :=
  ¬ (Function.Injective pos ∧ Typed.ClearS A.w (Typed.SameType pos ty) (Typed.candSet pos))

/-- The set `S` found on the result cells with the hit cell raised: a typed core of `k`
labels. -/
structure SmallFound (V I : Type) [Fintype V] (b k a : ℕ) (A : Instance V I b) (S : Finset V)
    (s : Store (SCell V I b k a)) : Prop where
  hit : s (smallHit V I b k a) = true
  result : ∀ v, s (.inl (.result v)) = vector S v
  core : Typed.Core A.w a S
  card : S.card = k

/-- The candidate `(pos, ty)` on the cursor cells of the levels from the `j`-th
position on. -/
def CandMatch (s : Store (SCell V I b k a)) (j : ℕ) (pos : Fin k → V) (ty : Fin k → Fin a) : Prop :=
  ∀ i : Fin k, j ≤ i.val → (∀ v, s (smallPosCell V I b k a i v) = decide (pos i = v)) ∧
    ∀ t, s (smallTyCell V I b k a i t) = decide (ty i = t)

/-- The cursor cells of the levels from the `j`-th position on each mark one label
and one type. -/
def CandMarked (s : Store (SCell V I b k a)) (j : ℕ) : Prop :=
  ∀ i : Fin k, j ≤ i.val → (∃ x : V, ∀ v, s (smallPosCell V I b k a i v) = decide (v = x)) ∧
    ∃ t : Fin a, ∀ t', s (smallTyCell V I b k a i t') = decide (t' = t)

/-- The candidate with the `i`-th position replaced. -/
def withPos (pos : Fin k → V) (i : Fin k) (x : V) : Fin k → V := fun j => if j = i then x else pos j

/-- The candidate's types with the `i`-th replaced. -/
def withTy (ty : Fin k → Fin a) (i : Fin k) (x : Fin a) : Fin k → Fin a := fun j => if j = i then x else ty j

omit [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- What is found survives changes outside the answer cells. -/
lemma SmallFound.congr {A : Instance V I b} {k : ℕ} {S : Finset V} {s s' : Store (SCell V I b k a)}
    (h : ∀ z, SmallAnswer V I b k a z → s' z = s z) (hf : SmallFound V I b k a A S s) :
    SmallFound V I b k a A S s' :=
  ⟨(h (smallHit V I b k a) trivial).trans hf.hit,
    fun v => (h (.inl (.result v)) trivial).trans (hf.result v), hf.core, hf.card⟩

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- Replacing a position by its value keeps the candidate. -/
lemma withPos_self (pos : Fin k → V) (i : Fin k) {x : V} (h : x = pos i) : withPos pos i x = pos := by
  show (fun j => if j = i then x else pos j) = pos
  funext j
  by_cases e : j = i <;> simp [e, h]

omit [Fintype V] [Enum V] [DecidableEq V] in
/-- The other positions of a candidate with a replaced position. -/
lemma withPos_ne (pos : Fin k → V) (i : Fin k) (x : V) {j : Fin k} (h : j ≠ i) :
    withPos pos i x j = pos j := by
  show (if j = i then x else pos j) = pos j
  rw [ite_eq_right h]

/-- The other types of a candidate's types with a replaced type. -/
lemma withTy_ne (ty : Fin k → Fin a) (i : Fin k) (x : Fin a) {j : Fin k} (h : j ≠ i) :
    withTy ty i x j = ty j := by
  show (if j = i then x else ty j) = ty j
  rw [ite_eq_right h]

/-- Replacing a type by its value keeps the candidate's types. -/
lemma withTy_self (ty : Fin k → Fin a) (i : Fin k) {x : Fin a} (h : x = ty i) : withTy ty i x = ty := by
  show (fun j => if j = i then x else ty j) = ty
  funext j
  by_cases e : j = i <;> simp [e, h]

/-- A decided equality is not changed by swapping its sides. -/
lemma small_decide_comm {α : Type} [DecidableEq α] (x y : α) :
    (decide (y = x) : Bool) = decide (x = y) := by
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- A candidate is determined by its bits on the cells of all its positions. -/
lemma CandMatch.ext {s : Store (SCell V I b k a)} {pos pos' : Fin k → V} {ty ty' : Fin k → Fin a}
    (h : CandMatch s 0 pos ty) (h' : CandMatch s 0 pos' ty') :
    pos = pos' ∧ ty = ty' := by
  constructor
  · funext i
    have e1 : s (smallPosCell V I b k a i (pos i)) = decide (pos i = pos i) :=
      (h i (Nat.zero_le _)).1 _
    have e2 : s (smallPosCell V I b k a i (pos i)) = decide (pos' i = pos i) :=
      (h' i (Nat.zero_le _)).1 _
    rw [e1] at e2
    exact (decide_of_eq e2 rfl).symm
  · funext i
    have e1 : s (smallTyCell V I b k a i (ty i)) = decide (ty i = ty i) :=
      (h i (Nat.zero_le _)).2 _
    have e2 : s (smallTyCell V I b k a i (ty i)) = decide (ty' i = ty i) :=
      (h' i (Nat.zero_le _)).2 _
    rw [e1] at e2
    exact (decide_of_eq e2 rfl).symm

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- A candidate on the cells from the `j`-th position on is on the cells from the `j'`-th
position on for `j ≤ j'`. -/
lemma CandMatch.mono {s : Store (SCell V I b k a)} {j j' : ℕ} (hj : j ≤ j') {pos : Fin k → V}
    {ty : Fin k → Fin a} (h : CandMatch s j pos ty) : CandMatch s j' pos ty :=
  fun i hi => h i (le_trans hj hi)

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- A candidate on the cells of a store is on the cells of any store that agrees with it
on the cells from its first position on. -/
lemma CandMatch.transfer {s s₁ : Store (SCell V I b k a)} {j : ℕ} {pos : Fin k → V} {ty : Fin k → Fin a}
    (keep : ∀ z, SmallFixed V I b k a j z → s₁ z = s z) (h : CandMatch s j pos ty) :
    CandMatch s₁ j pos ty :=
  fun i hi => ⟨fun v => (keep _ (.pos i v hi)).trans ((h i hi).1 v),
    fun t => (keep _ (.ty i t hi)).trans ((h i hi).2 t)⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- The marks of a store are the marks of any store that agrees with it on the cells from
the first marked position on. -/
lemma CandMarked.transfer {s s₁ : Store (SCell V I b k a)} {j : ℕ}
    (keep : ∀ z, SmallFixed V I b k a j z → s₁ z = s z) (h : CandMarked s j) :
    CandMarked s₁ j := by
  intro i hi
  obtain ⟨⟨x, hx⟩, t, ht⟩ := h i hi
  exact ⟨⟨x, fun v => (keep _ (.pos i v hi)).trans (hx v)⟩,
    ⟨t, fun t' => (keep _ (.ty i t' hi)).trans (ht t')⟩⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- No position is constrained from the last position on. -/
lemma CandMarked.any {s : Store (SCell V I b k a)} : CandMarked s k := by
  intro i hi
  exact absurd hi (by simp)

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- A marked store from the first position on carries a candidate. -/
lemma CandMarked.cand {s : Store (SCell V I b k a)} (h : CandMarked s 0) :
    ∃ pos : Fin k → V, ∃ ty : Fin k → Fin a, CandMatch s 0 pos ty := by
  have hp : ∀ i : Fin k, ∃ x : V, ∀ v, s (smallPosCell V I b k a i v) = decide (v = x) :=
    fun i => (h i (Nat.zero_le _)).1
  have ht : ∀ i : Fin k, ∃ t : Fin a, ∀ t', s (smallTyCell V I b k a i t') = decide (t' = t) :=
    fun i => (h i (Nat.zero_le _)).2
  choose pos hp using hp
  choose ty ht using ht
  exact ⟨pos, ty, fun i _ => ⟨fun v => (hp i v).trans (small_decide_comm (pos i) v),
    fun t => (ht i t).trans (small_decide_comm (ty i) t)⟩⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- The position a candidate's cursor marks is the candidate's position. -/
lemma CandMatch.pos_eq {s : Store (SCell V I b k a)} {j : ℕ} {pos : Fin k → V} {ty : Fin k → Fin a}
    {i : Fin k} {x : V} (h : CandMatch s j pos ty) (hj : j ≤ i.val)
    (cur : ∀ v, s (smallPosCell V I b k a i v) = decide (v = x)) : pos i = x := by
  have e1 : s (smallPosCell V I b k a i x) = decide (pos i = x) := (h i hj).1 x
  have e2 : s (smallPosCell V I b k a i x) = decide (x = x) := cur x
  exact decide_of_eq (e2.symm.trans e1) rfl

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq I] in
/-- The kept cells agree with the start store, the cursor of the `i`-th position marks
`y` and the cursor of its type marks `x`: the candidate of the start store from `i+1` on,
with its `i`-th position `y` and its `i`-th type `x`, is on the cells from `i` on. -/
lemma CandMatch.putTy {s s₁ : Store (SCell V I b k a)} {i : Fin k} {x : Fin a} {y : V}
    {pos : Fin k → V} {ty : Fin k → Fin a}
    (h : CandMatch s (i.val+1) pos ty)
    (keep : ∀ z, SmallKeep V I b k a i.val z → s₁ z = s z)
    (cur : ∀ t, s₁ (smallTyCell V I b k a i t) = decide (t = x))
    (curp : ∀ v, s₁ (smallPosCell V I b k a i v) = decide (v = y)) :
    CandMatch s₁ i.val (withPos pos i y) (withTy ty i x) := by
  intro j hj
  by_cases e : j = i
  · subst e
    refine ⟨fun v => (curp v).trans ?_, fun t => (cur t).trans ?_⟩
    · rw [small_decide_comm]
      exact decide_eq_decide.mpr (by simp [withPos])
    · rw [small_decide_comm]
      exact decide_eq_decide.mpr (by simp [withTy])
  · have hj' : i.val + 1 ≤ j.val := by omega
    have hj'' : j ≠ i := by omega
    rw [withPos_ne pos i y hj'', withTy_ne ty i x hj'']
    exact ⟨fun v => (keep _ (.pos j v (by omega))).trans ((h j hj').1 v),
      fun t => (keep _ (.ty j t hj')).trans ((h j hj').2 t)⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The wiring of the candidate program: the registers are apart from the zero cell, the
inputs and each other. -/
lemma smallWiring :
    Wiring (A := SCell V I b k a) (I := CandPin V I b k a) (.inl .zero) (smallIn V I b k a)
      (fun t => .inl (.tape t)) := by
  refine ⟨fun t => by simp, fun t i => by
    cases i with
    | inl i' => simp [smallIn]
    | inr i' =>
      cases i' with
      | inl p => obtain ⟨j, v⟩ := p; simp [smallIn, smallPosCell]
      | inr q => obtain ⟨j, t'⟩ := q; simp [smallIn, smallTyCell],
    fun t u h => by simp at h; exact h⟩

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- The outputs go to pairwise different cells. -/
lemma smallOutCell_inj (o o' : CandOut V) (h : smallOutCell V I b k a o = smallOutCell V I b k a o') :
    o = o' := by
  rcases o with (v | _ | _) <;> rcases o' with (v' | _ | _)
  · exact congrArg Sum.inl (Slot.result.inj (Sum.inl.inj h))
  all_goals first | rfl | simp [smallOutCell] at h

/-- The body for the candidate `(pos, ty)` on its cells: after at most `smallBodyTime`
steps the hit cell is raised with the candidate's set, a typed core, on the result cells,
or the candidate is rejected. -/
theorem smallBody_sim (A : Instance V I b) (pos : Fin k → V) (ty : Fin k → Fin a)
    (s : Store (SCell V I b k a)) (hl : SmallLoaded V I b k a A s) (hh : s (smallHit V I b k a) = false)
    (hm : CandMatch s 0 pos ty) :
    ∃ s' t, Runs (smallBody V I b k a) s s' t ∧
      (s' (smallHit V I b k a) = true ∨ SmallRejected A pos ty) ∧
      (s' (smallHit V I b k a) = true →
        Function.Injective pos ∧ Typed.ClearS A.w (Typed.SameType pos ty) (Typed.candSet pos) ∧
        ∀ v, s' (.inl (.result v)) = vector (Typed.candSet pos) v) ∧
      t ≤ smallBodyTime (Fintype.card V) k a b := by
  have hsize := cand_size (V := V) (I := I) b k a
  have nd : (smallOuts V).Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.map (fun v v' h => Sum.inl.inj h) Enum.nodup, by simp, ?_⟩
    intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨v, -, rfl⟩ := hz
    simp
  have cr : ∀ (o : CandOut V) t, smallOutCell V I b k a o ≠ .inl (Slot.tape t) := by
    intro o t h
    rcases o with (_ | _ | _) <;> simp [smallOutCell] at h
  have cz : ∀ o : CandOut V, smallOutCell V I b k a o ≠ .inl .zero := by
    intro o h
    rcases o with (_ | _ | _) <;> simp [smallOutCell] at h
  have cin : ∀ (o : CandOut V) (i : CandPin V I b k a), smallOutCell V I b k a o ≠ smallIn V I b k a i := by
    intro o i h
    rcases o with (v | _ | _)
    · cases i with
      | inl i' =>
        have h' : Sum.inl (Slot.result v) = Sum.inl (Slot.input (Sum.inl i')) := h
        cases h'
      | inr i' =>
        cases i' with
        | inl p =>
          obtain ⟨j, v'⟩ := p
          have h' : Sum.inl (Slot.result v) = Sum.inl (Slot.input (Sum.inr (Sum.inl (j, v')))) := h
          cases h'
        | inr q =>
          obtain ⟨j, t⟩ := q
          have h' : Sum.inl (Slot.result v) = Sum.inl (Slot.input (Sum.inr (Sum.inr (j, t)))) := h
          cases h'
    · cases i with
      | inl i' =>
        have h' : Sum.inr SmallAux.distinct = Sum.inl (Slot.input (Sum.inl i')) := h
        cases h'
      | inr i' =>
        cases i' with
        | inl p =>
          obtain ⟨j, v'⟩ := p
          have h' : Sum.inr SmallAux.distinct = Sum.inl (Slot.input (Sum.inr (Sum.inl (j, v')))) := h
          cases h'
        | inr q =>
          obtain ⟨j, t⟩ := q
          have h' : Sum.inr SmallAux.distinct = Sum.inl (Slot.input (Sum.inr (Sum.inr (j, t)))) := h
          cases h'
    · cases i with
      | inl i' =>
        have h' : Sum.inr SmallAux.clear = Sum.inl (Slot.input (Sum.inl i')) := h
        cases h'
      | inr i' =>
        cases i' with
        | inl p =>
          obtain ⟨j, v'⟩ := p
          have h' : Sum.inr SmallAux.clear = Sum.inl (Slot.input (Sum.inr (Sum.inl (j, v')))) := h
          cases h'
        | inr q =>
          obtain ⟨j, t⟩ := q
          have h' : Sum.inr SmallAux.clear = Sum.inl (Slot.input (Sum.inr (Sum.inr (j, t)))) := h
          cases h'
  have hx : (fun i => s (smallIn V I b k a i)) = candLoad (A, pos, ty) := by
    funext i
    cases i with
    | inl i' => exact hl.input i'
    | inr i' =>
      cases i' with
      | inl p =>
        obtain ⟨j, v⟩ := p
        exact ((hm j (Nat.zero_le _)).1 v).trans (decide_iff Iff.rfl)
      | inr q =>
        obtain ⟨j, t⟩ := q
        exact ((hm j (Nat.zero_le _)).2 t).trans (decide_iff Iff.rfl)
  obtain ⟨s₁, r₁, out₁, keep₁⟩ := net_run smallWiring (candNet V I b k a) (smallOuts V)
    (smallOutCell V I b k a) nd smallOutCell_inj cr cz cin s hl.zero
  have inl : ∀ v : V, .inl v ∈ smallOuts V := fun v =>
    List.mem_append_left _ (List.mem_map.mpr ⟨v, Enum.full v, rfl⟩)
  have inr1 : (.inr (.inl ()) : CandOut V) ∈ smallOuts V := by simp [smallOuts]
  have inr2 : (.inr (.inr ()) : CandOut V) ∈ smallOuts V := by simp [smallOuts]
  have olen : (smallOuts V).length = Fintype.card V + 2 := by
    simp only [smallOuts, List.length_append, List.length_map, List.length_cons, List.length_nil,
      Enum.count]
  have hv : ∀ v, s₁ (.inl (.result v)) = vector (Typed.candSet pos) v := by
    intro v
    have h := out₁ _ (inl v)
    rw [show smallOutCell V I b k a (.inl v) = Sum.inl (Slot.result v) from rfl] at h
    rw [h, hx]
    exact (cand_run_set (A, pos, ty) v).trans (decide_iff Iff.rfl)
  have hdist : s₁ (smallDistinct V I b k a) = true ↔ Function.Injective pos := by
    have h : s₁ (smallOutCell V I b k a (.inr (.inl ()))) =
        (candNet V I b k a).run (candLoad (A, pos, ty)) (.inr (.inl ())) :=
      (out₁ _ inr1).trans (by rw [hx])
    rw [show smallOutCell V I b k a (.inr (.inl ())) = Sum.inr SmallAux.distinct from rfl] at h
    rw [show smallDistinct V I b k a = Sum.inr SmallAux.distinct from rfl, h, cand_compiled_distinct]
  have hclear : s₁ (smallClear V I b k a) = true ↔
      Typed.ClearS A.w (Typed.SameType pos ty) (Typed.candSet pos) := by
    have h : s₁ (smallOutCell V I b k a (.inr (.inr ()))) =
        (candNet V I b k a).run (candLoad (A, pos, ty)) (.inr (.inr ())) :=
      (out₁ _ inr2).trans (by rw [hx])
    rw [show smallOutCell V I b k a (.inr (.inr ())) = Sum.inr SmallAux.clear from rfl] at h
    rw [show smallClear V I b k a = Sum.inr SmallAux.clear from rfl, h, cand_compiled_clear']
  have hit₁ : s₁ (smallHit V I b k a) = false :=
    (keep₁ _ (fun t ht => by simp [smallHit]) (fun o ho => by
      rcases o with (_ | _ | _) <;> simp [smallOutCell, smallHit])).trans hh
  have steps : (candNet V I b k a).ops.length + (smallOuts V).length ≤
      candCost (Fintype.card V) k a b + Fintype.card V + 2 := by
    rw [olen]; omega
  unfold smallBodyTime
  by_cases hd : Function.Injective pos
  · by_cases hc : Typed.ClearS A.w (Typed.SameType pos ty) (Typed.candSet pos)
    · have hd' : s₁ (smallDistinct V I b k a) = true := hdist.mpr hd
      have hc' : s₁ (smallClear V I b k a) = true := hclear.mpr hc
      have rp : Runs (put true (smallHit V I b k a)) s₁
          (Function.update s₁ (smallHit V I b k a) true) 1 := run_put _ _ _
      have inner : Runs (Cmd.test (smallClear V I b k a) (put true (smallHit V I b k a)) .nop) s₁
          (Function.update s₁ (smallHit V I b k a) true) (1 + 1) := Runs.yes hc' rp
      have outer : Runs (Cmd.test (smallDistinct V I b k a) (Cmd.test (smallClear V I b k a)
          (put true (smallHit V I b k a)) .nop) .nop) s₁
          (Function.update s₁ (smallHit V I b k a) true) (1 + (1 + 1)) := Runs.yes hd' inner
      refine ⟨_, _, r₁.seq outer, Or.inl (Function.update_self _ _ _), fun _ => ⟨hd, hc, fun v => by
        rw [Function.update_of_ne (by simp [smallHit]), hv v]⟩, ?_⟩
      omega
    · have hd' : s₁ (smallDistinct V I b k a) = true := hdist.mpr hd
      have hc' : s₁ (smallClear V I b k a) = false := by
        cases hb : s₁ (smallClear V I b k a) with
        | false => rfl
        | true => exact absurd (hclear.mp hb) hc
      have inner : Runs (Cmd.test (smallClear V I b k a) (put true (smallHit V I b k a)) .nop) s₁
          s₁ (1 + 0) := Runs.no hc' (Runs.nop s₁)
      have outer : Runs (Cmd.test (smallDistinct V I b k a) (Cmd.test (smallClear V I b k a)
          (put true (smallHit V I b k a)) .nop) .nop) s₁ s₁ (1 + (1 + 0)) := Runs.yes hd' inner
      exact ⟨_, _, r₁.seq outer, Or.inr fun h => hc h.2,
        fun h => Bool.noConfusion (hit₁.symm.trans h), by omega⟩
  · have hd' : s₁ (smallDistinct V I b k a) = false := by
      cases hb : s₁ (smallDistinct V I b k a) with
      | false => rfl
      | true => exact absurd (hdist.mp hb) hd
    have outer : Runs (Cmd.test (smallDistinct V I b k a) (Cmd.test (smallClear V I b k a)
        (put true (smallHit V I b k a)) .nop) .nop) s₁ s₁ (1 + 0) := Runs.no hd' (Runs.nop s₁)
    exact ⟨_, _, r₁.seq outer, Or.inr fun h => hd h.1,
      fun h => Bool.noConfusion (hit₁.symm.trans h), by omega⟩

/-- The levels below the `j`-th position: from a store with a clear hit cell whose cursor
cells from the `j`-th position on are marked, the command stops with the hit cell and a
found set, or has rejected every candidate that agrees with the store from the `j`-th
position on, in at most `smallLevelsTime n k a b j` steps. -/
theorem smallLevels_sim (A : Instance V I b) : ∀ (j : ℕ) (hj : j ≤ k),
    ∀ s : Store (SCell V I b k a), SmallLoaded V I b k a A s → s (smallHit V I b k a) = false →
    CandMarked s j →
    ∃ s' t, Runs (smallLevels V I b k a j hj) s s' t ∧
      (s' (smallHit V I b k a) = true ∨
        ∀ pos : Fin k → V, ∀ ty : Fin k → Fin a, CandMatch s j pos ty →
          SmallRejected A pos ty) ∧
      (s' (smallHit V I b k a) = true → ∃ S, SmallFound V I b k a A S s') ∧
      t ≤ smallLevelsTime (Fintype.card V) k a b j := by
  intro j
  induction j with
  | zero =>
    intro _ s hl hh hm
    obtain ⟨pos, ty, hmt⟩ := hm.cand
    obtain ⟨s', t, run, res, found, le⟩ := smallBody_sim A pos ty s hl hh hmt
    refine ⟨s', t, run, ?_, fun h => ?_, le⟩
    · rcases res with h | h
      · exact Or.inl h
      · refine Or.inr fun pos' ty' hm' => ?_
        obtain ⟨e1, e2⟩ := CandMatch.ext hmt hm'
        rw [← e1, ← e2]
        exact h
    · obtain ⟨hinj, hc, hv⟩ := found h
      exact ⟨Typed.candSet pos, h, hv, Typed.core_of_cand hinj hc, Typed.card_candSet hinj⟩
  | succ j ih =>
    intro hj s hl hh hm₀
    -- the level of the type of the `j`-th position, from a store whose position cells of `j` mark `x`
    have hinner : ∀ x ∈ Enum.items V, ∀ s₁ : Store (SCell V I b k a),
        SmallLoaded V I b k a A s₁ → (∀ z, SmallFixed V I b k a (j+1) z → s₁ z = s z) →
        s₁ (smallHit V I b k a) = false →
        (∀ v ∈ Enum.items V, s₁ (smallPosCell V I b k a ⟨j, hj⟩ v) = decide (v = x)) →
        ∃ s' t, Runs (smallTyRun V I b k a ⟨j, hj⟩ (smallLevels V I b k a j (Nat.le_of_succ_le hj)))
            s₁ s' t ∧
          (s' (smallHit V I b k a) = true ∨
            ∀ pos : Fin k → V, ∀ ty : Fin k → Fin a, CandMatch s (j+1) pos ty →
              pos ⟨j, hj⟩ = x → SmallRejected A pos ty) ∧
          (s' (smallHit V I b k a) = true → ∃ S, SmallFound V I b k a A S s') ∧
          t ≤ levelTime (Fintype.card (Fin a)) (smallLevelsTime (Fintype.card V) k a b j) := by
      intro x _ s₁ hL keep hh₁ hcur
      have hm₁ : CandMarked s₁ (j+1) := hm₀.transfer keep
      -- the body of the type level for the type `y`
      have hbody : ∀ y ∈ Enum.items (Fin a), ∀ s₂ : Store (SCell V I b k a),
          SmallLoaded V I b k a A s₂ → (∀ z, SmallKeep V I b k a j z → s₂ z = s₁ z) →
          s₂ (smallHit V I b k a) = false →
          (∀ t ∈ Enum.items (Fin a), s₂ (smallTyCell V I b k a ⟨j, hj⟩ t) = decide (t = y)) →
          ∃ s' t, Runs (smallLevels V I b k a j (Nat.le_of_succ_le hj)) s₂ s' t ∧
            (s' (smallHit V I b k a) = true ∨
              ∀ pos : Fin k → V, ∀ ty : Fin k → Fin a, CandMatch s₁ (j+1) pos ty →
                pos ⟨j, hj⟩ = x → ty ⟨j, hj⟩ = y → SmallRejected A pos ty) ∧
            (s' (smallHit V I b k a) = true → ∃ S, SmallFound V I b k a A S s') ∧
            t ≤ smallLevelsTime (Fintype.card V) k a b j := by
        intro y _ s₂ hL₂ keep₂ hh₂ hcur₂
        have keepS : ∀ z, SmallFixed V I b k a (j+1) z → s₂ z = s₁ z := by
          intro z hz
          refine keep₂ z ?_
          cases hz with
          | pos i v hi => exact .pos i v (by omega)
          | ty i t hi => exact .ty i t (by omega)
        have curp : ∀ v, s₂ (smallPosCell V I b k a ⟨j, hj⟩ v) = decide (v = x) := fun v =>
          (keep₂ _ (.pos ⟨j, hj⟩ v (Nat.le_refl j))).trans (hcur v (Enum.full v))
        have hm₂ : CandMarked s₂ j := by
          intro i hi
          by_cases e : i = ⟨j, hj⟩
          · subst e
            exact ⟨⟨x, curp⟩, ⟨y, fun t' => hcur₂ t' (Enum.full t')⟩⟩
          · have hi' : j + 1 ≤ i.val := by
              have hik : i.val < k := i.isLt
              have hjk : j < k := by simp at hj; omega
              have hne : i.val ≠ j := fun h => e (Fin.ext h)
              omega
            obtain ⟨⟨x₀, hx₀⟩, t₀, ht₀⟩ := hm₁ i hi'
            exact ⟨⟨x₀, fun v => (keep₂ _ (.pos i v (by omega))).trans (hx₀ v)⟩,
              ⟨t₀, fun t' => (keep₂ _ (.ty i t' hi')).trans (ht₀ t')⟩⟩
        obtain ⟨s₃, t, run, res, found, le⟩ :=
          ih (Nat.le_of_succ_le hj) s₂ hL₂ hh₂ hm₂
        refine ⟨s₃, t, run, ?_, found, le⟩
        rcases res with h | h
        · exact Or.inl h
        · refine Or.inr fun pos ty hm hx hy => ?_
          have hm₃ : CandMatch s₂ j (withPos pos ⟨j, hj⟩ x) (withTy ty ⟨j, hj⟩ y) :=
            CandMatch.putTy hm
              (fun z hz => keep₂ z (by
                cases hz with
                | pos i v hi => exact .pos i v (by omega)
                | ty i t hi => exact .ty i t (by omega)))
              (fun t => hcur₂ t (Enum.full t)) curp
          have := h _ _ hm₃
          rw [withPos_self pos ⟨j, hj⟩ hx.symm, withTy_self ty ⟨j, hj⟩ hy.symm] at this
          exact this
      obtain ⟨s', u, run, res, found, _, _, _, le⟩ :=
        Level.wrap_sim (smallTyLevel V I b k a ⟨j, hj⟩) (smallHit V I b k a)
          (smallLevels V I b k a j (Nat.le_of_succ_le hj)) (Enum.items (Fin a))
          (smallTyLevel_apart ⟨j, hj⟩ hj) (Fintype.card (Fin a)) Emit.Enum.count.le
          (Keep := SmallKeep V I b k a j)
          (fun z hz => ⟨SmallKeep.not_tyLevel hj hz,
            fun hw => SmallKeep.not_written hz (smallLevels_writes j _ z hw), SmallKeep.not_hit hz⟩)
          (Base := SmallLoaded V I b k a A)
          (fun s₁ s₂ h hL => SmallLoaded.congr (fun z hz => h z
            (fun hc => (smallTyLevel_quiet hc).1 hz)
            (fun hw => smallLevels_dataFree j _ hw hz)
            (fun e => small_hit_not e hz)) hL)
          (Q := fun y => ∀ pos : Fin k → V, ∀ ty : Fin k → Fin a, CandMatch s₁ (j+1) pos ty →
            pos ⟨j, hj⟩ = x → ty ⟨j, hj⟩ = y → SmallRejected A pos ty)
          (W := fun s' => ∃ S, SmallFound V I b k a A S s')
          (T := smallLevelsTime (Fintype.card V) k a b j)
          (fun s₁ s₂ h ⟨S, hf⟩ => ⟨S, SmallFound.congr (fun z hz =>
            h z (Level.not_rest_of (Level.not_cells_of
              (fun z' hz' => (smallTyLevel_quiet hz').2.1) hz))) hf⟩)
          hL hh₁ hbody
      refine ⟨s', u, run, ?_, found, le⟩
      · rcases res with h | h
        · exact Or.inl h
        · exact Or.inr fun pos ty hm hx =>
          h (ty ⟨j, hj⟩) (Enum.full _) pos ty (hm.transfer keep) hx rfl
    obtain ⟨s', u, run, res, found, _, _, _, le⟩ :=
      Level.wrap_sim (smallPosLevel V I b k a ⟨j, hj⟩) (smallHit V I b k a)
        (smallTyRun V I b k a ⟨j, hj⟩ (smallLevels V I b k a j (Nat.le_of_succ_le hj))) (Enum.items V)
        (smallPosLevel_apart ⟨j, hj⟩ hj) (Fintype.card V) Emit.Enum.count.le
        (Keep := SmallFixed V I b k a (j+1))
        (fun _ hz => ⟨SmallFixed.not_posLevel hj hz,
          fun hw => SmallFixed.not_written (Nat.le_succ j) hz
            (smallLevels_writes j _ _ ((smallTyRun_writes ⟨j, hj⟩ _ hw).resolve_left
              (fun hc => SmallFixed.not_tyLevel hj hz hc))),
          SmallFixed.not_hit hz⟩)
        (Base := SmallLoaded V I b k a A)
        (fun s₁ s₂ h hL => SmallLoaded.congr (fun z hz => h z
          (fun hc => (smallPosLevel_quiet hc).1 hz)
          (fun hw => smallTyRun_dataFree ⟨j, hj⟩ hj hw hz)
          (fun e => small_hit_not e hz)) hL)
        (Q := fun x => ∀ pos : Fin k → V, ∀ ty : Fin k → Fin a, CandMatch s (j+1) pos ty →
          pos ⟨j, hj⟩ = x → SmallRejected A pos ty)
        (W := fun s' => ∃ S, SmallFound V I b k a A S s')
        (T := levelTime (Fintype.card (Fin a)) (smallLevelsTime (Fintype.card V) k a b j))
        (fun s₁ s₂ h ⟨S, hf⟩ => ⟨S, SmallFound.congr (fun z hz =>
          h z (Level.not_rest_of (Level.not_cells_of
            (fun z' hz' => (smallPosLevel_quiet hz').2.1) hz))) hf⟩)
        hl hh hinner
    refine ⟨s', u, run, ?_, found, ?_⟩
    · rcases res with h | h
      · exact Or.inl h
      · exact Or.inr fun pos ty hm => h (pos ⟨j, hj⟩) (Enum.full _) pos ty hm rfl
    · rw [Enum.count (I := V), Fintype.card_fin] at le
      exact le

/-- The enumeration on cells: from any store with a clear zero cell, the data and a clear
hit cell, the command stops with the hit cell and a found set, or has rejected every
candidate, which is when the abstract exact-size enumeration fails. -/
theorem smallSearchCmd_sim (A : Instance V I b) (s : Store (SCell V I b k a))
    (hl : SmallLoaded V I b k a A s) (hh : s (smallHit V I b k a) = false) :
    ∃ s' t, Runs (smallSearchCmd V I b k a) s s' t ∧
      (s' (smallHit V I b k a) = true ∨
        ∀ pos : Fin k → V, ∀ ty : Fin k → Fin a, SmallRejected A pos ty) ∧
      (s' (smallHit V I b k a) = true → ∃ S, SmallFound V I b k a A S s') ∧
      t ≤ smallTime (Fintype.card V) k a b := by
  obtain ⟨s', t, run, res, found, le⟩ := smallLevels_sim A k le_rfl s hl hh CandMarked.any
  refine ⟨s', t, run, ?_, found, le⟩
  rcases res with h | h
  · exact Or.inl h
  · exact Or.inr fun pos ty => h pos ty (fun i hi => absurd hi (by have := i.isLt; omega))

/-- The enumeration on cells fails exactly when the abstract exact-size enumeration fails. -/
theorem smallSearchCmd_run (A : Instance V I b) (s : Store (SCell V I b k a))
    (hl : SmallLoaded V I b k a A s) (hh : s (smallHit V I b k a) = false) :
    ∃ s' u, Runs (smallSearchCmd V I b k a) s s' u ∧
      (s' (smallHit V I b k a) = false ↔ Typed.smallSearch A.w a k = none) ∧
      (s' (smallHit V I b k a) = true → ∃ S, SmallFound V I b k a A S s') ∧
      u ≤ smallTime (Fintype.card V) k a b := by
  obtain ⟨s', t, run, res, found, le⟩ := smallSearchCmd_sim A s hl hh
  refine ⟨s', t, run, ?_, found, le⟩
  constructor
  · intro h
    rcases res with h' | h'
    · rw [h'] at h
      exact Bool.noConfusion h
    · exact Typed.smallSearch_none_iff_cand.mpr fun pos ty hpos => h' pos ty hpos
  · intro h
    cases hf : s' (smallHit V I b k a) with
    | false => rfl
    | true =>
        obtain ⟨S, FS⟩ := found hf
        exact ((Typed.smallSearch_none_iff (w := A.w) (a := a) (k := k)).mp h ⟨S, FS.card, FS.core⟩).elim

/-- Where the exact-size enumeration is the recognizer, the cell enumeration decides
exactly: it fails exactly when the recognizer fails, which is when no typed core lies
within the deletion budget. -/
theorem smallSearchCmd_decides (A : Instance V I b) (m : ℕ) (hkm : k = Fintype.card V - m)
    (hnm : Fintype.card V ≤ 2 * a + m) (s : Store (SCell V I b k a)) (hl : SmallLoaded V I b k a A s)
    (hh : s (smallHit V I b k a) = false) :
    ∃ s' u, Runs (smallSearchCmd V I b k a) s s' u ∧
      (s' (smallHit V I b k a) = false ↔ Typed.recognizeCore A.w a m = none) ∧
      (s' (smallHit V I b k a) = true → ∃ S, SmallFound V I b k a A S s') ∧
      u ≤ smallTime (Fintype.card V) k a b := by
  have he : Typed.recognizeCore A.w a m = Typed.smallSearch A.w a k := by
    unfold Typed.recognizeCore
    rw [hkm]
    simp only [hnm, ite_true]
  obtain ⟨s', u, run, iff, found, le⟩ := smallSearchCmd_run A s hl hh
  exact ⟨s', u, run, he ▸ iff, found, le⟩

end Simulation

/-! ### Code and cells -/

section Size
variable {V I : Type} [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] {b k a : ℕ}

omit [DecidableEq V] in
/-- The outputs are one per label and two flags. -/
lemma smallOuts_length : (smallOuts V).length = Fintype.card V + 2 := by
  simp only [smallOuts, List.length_append, List.length_map, List.length_cons, List.length_nil,
    Enum.count]

/-- The code of the body. -/
theorem smallBody_size : (smallBody V I b k a).size ≤ smallBodyCode (Fintype.card V) k a b := by
  have h := cand_size (V := V) (I := I) b k a
  simp only [smallBody, Cmd.size, netCmd, size_tape, copy, size_each_gate, smallOuts_length, put]
  unfold smallBodyCode
  omega

/-- The code of the levels below the `j`-th position. -/
theorem smallLevels_size : ∀ (j : ℕ) (hj : j ≤ k),
    (smallLevels V I b k a j hj).size ≤ smallLevelsCode (Fintype.card V) k a b j
  | 0, _ => smallBody_size
  | j+1, hj => by
      show (Level.run (smallPosLevel V I b k a ⟨j, hj⟩) (Fintype.card V) (Enum.items V)
        (smallHit V I b k a) (smallTyRun V I b k a ⟨j, hj⟩ (smallLevels V I b k a j
          (Nat.le_of_succ_le hj)))).size ≤ _
      rw [Level.run_size (A := SCell V I b k a) (α := V), smallTyRun,
        Level.run_size (A := SCell V I b k a) (α := Fin a), Enum.count (I := Fin a),
        Enum.count (I := V), Fintype.card_fin]
      have h := smallLevels_size j (Nat.le_of_succ_le hj)
      show _ ≤ smallLevelsCode (Fintype.card V) k a b j + (12 * Fintype.card V + 23) + (12 * a + 23)
      omega

/-- The code of the enumeration: linear in each factor and in the code of one candidate. -/
theorem smallSearchCmd_size : (smallSearchCmd V I b k a).size ≤ smallCode (Fintype.card V) k a b :=
  smallLevels_size k le_rfl

/-- The cells the body may mention besides the inputs. -/
def SmallAllowed (V I : Type) (b k a g : ℕ) : SCell V I b k a → Prop
  | .inl (.tape t) => t < g
  | .inl .zero => True
  | .inl (.input _) => True
  | .inl (.result _) => True
  | .inr _ => True
  | _ => False

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- Every input cell is allowed. -/
lemma smallIn_allowed {g : ℕ} (i : CandPin V I b k a) : SmallAllowed V I b k a g (smallIn V I b k a i) := by
  cases i with
  | inl i' => exact trivial
  | inr i' =>
    cases i' with
    | inl p => obtain ⟨j, v⟩ := p; exact trivial
    | inr q => obtain ⟨j, t⟩ := q; exact trivial

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- Every output cell is allowed. -/
lemma smallOutCell_allowed {g : ℕ} (o : CandOut V) :
    SmallAllowed V I b k a g (smallOutCell V I b k a o) := by
  rcases o with (_ | _ | _) <;> exact trivial

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- Every cell of a position's level is allowed. -/
lemma smallPosLevel_allowed {i : Fin k} {l : List V} {g : ℕ} {z : SCell V I b k a}
    (h : z ∈ (smallPosLevel V I b k a i).cells l) : SmallAllowed V I b k a g z := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨v, _, e⟩ | ⟨v, _, e⟩ | e | e) <;>
    subst e <;> exact trivial

omit [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I] in
/-- Every cell of a type's level is allowed. -/
lemma smallTyLevel_allowed {i : Fin k} {l : List (Fin a)} {g : ℕ} {z : SCell V I b k a}
    (h : z ∈ (smallTyLevel V I b k a i).cells l) : SmallAllowed V I b k a g z := by
  rcases (Level.mem_cells_iff _ _ z).mp h with (⟨t, _, e⟩ | ⟨t, _, e⟩ | e | e) <;>
    subst e <;> exact trivial

/-- The body mentions only allowed cells. -/
theorem smallBody_uses {g : ℕ} (hg : (candNet V I b k a).ops.length ≤ g) :
    (smallBody V I b k a).Uses (SmallAllowed V I b k a g) := by
  exact ⟨uses_net (by simp [SmallAllowed]) smallIn_allowed
    (fun t ht => by simp only [SmallAllowed]; omega) smallOutCell_allowed,
    ⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩⟩

/-- The levels below the `j`-th position mention only allowed cells. -/
theorem smallLevels_uses {g : ℕ} (hg : (candNet V I b k a).ops.length ≤ g) :
    ∀ (j : ℕ) (hj : j ≤ k), (smallLevels V I b k a j hj).Uses (SmallAllowed V I b k a g)
  | 0, _ => smallBody_uses hg
  | j+1, hj => by
      show (Level.run (smallPosLevel V I b k a ⟨j, hj⟩) (Fintype.card V) (Enum.items V)
        (smallHit V I b k a) (smallTyRun V I b k a ⟨j, hj⟩ (smallLevels V I b k a j
          (Nat.le_of_succ_le hj)))).Uses _
      exact Level.run_uses _ _ _ _ _ (fun z hz => smallPosLevel_allowed hz) trivial
        (Level.run_uses _ _ _ _ _ (fun z hz => smallTyLevel_allowed hz) trivial
          (smallLevels_uses hg j (Nat.le_of_succ_le hj)))

/-- The enumeration mentions only allowed cells. -/
theorem smallSearchCmd_uses {g : ℕ} (hg : (candNet V I b k a).ops.length ≤ g) :
    (smallSearchCmd V I b k a).Uses (SmallAllowed V I b k a g) :=
  smallLevels_uses hg k le_rfl

/-- The cells a command mentions besides the inputs. -/
def smallWork (p : Cmd (SCell V I b k a)) : Finset (SCell V I b k a) :=
  p.cells.filter fun z => ∀ i, z ≠ smallIn V I b k a i

/-- The cells of the program and the scratch of the levels. -/
def smallPlace (V I : Type) (b k a g : ℕ) :
    (Fin g ⊕ Option V) ⊕ ((Fin k × (V ⊕ Fin 2)) ⊕ (Fin k × (Fin a ⊕ Fin 2)) ⊕ Fin 3) →
      SCell V I b k a
  | .inl (.inl t) => .inl (.tape t)
  | .inl (.inr none) => .inl .zero
  | .inl (.inr (some v)) => .inl (.result v)
  | .inr (.inl (i, .inl v)) => .inr (.waitPos i v)
  | .inr (.inl (i, .inr 0)) => .inr (.seenPos i)
  | .inr (.inl (i, .inr _)) => .inr (.goPos i)
  | .inr (.inr (.inl (i, .inl t))) => .inr (.waitTy i t)
  | .inr (.inr (.inl (i, .inr 0))) => .inr (.seenTy i)
  | .inr (.inr (.inl (i, .inr _))) => .inr (.goTy i)
  | .inr (.inr (.inr 0)) => .inr .distinct
  | .inr (.inr (.inr 1)) => .inr .clear
  | .inr (.inr (.inr _)) => .inr .hit

/-- The room of the enumeration: the program's cells and the scratch of the levels. -/
def smallRoom (V I : Type) [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq I]
    (b k a g : ℕ) : Finset (SCell V I b k a) :=
  univ.image (smallPlace V I b k a g)

/-- Every allowed cell other than an input lies in the room. -/
lemma mem_smallRoom {g : ℕ} {z : SCell V I b k a} (h : SmallAllowed V I b k a g z)
    (hz : ∀ i, z ≠ smallIn V I b k a i) : z ∈ smallRoom V I b k a g := by
  simp only [smallRoom, mem_image, mem_univ, true_and]
  rcases z with (z' | z')
  · rcases z' with (_ | i | t | _ | v | _ | _ | _ | _ | _ | _ | _ | _)
    · exact ⟨Sum.inl (Sum.inr none), rfl⟩
    · cases i with
      | inl i' => exact (hz (Sum.inl i') (by simp [smallIn])).elim
      | inr i' =>
        cases i' with
        | inl p =>
          obtain ⟨j, v⟩ := p
          exact (hz (Sum.inr (Sum.inl (j, v))) (by simp [smallIn, smallPosCell])).elim
        | inr q =>
          obtain ⟨j, t⟩ := q
          exact (hz (Sum.inr (Sum.inr (j, t))) (by simp [smallIn, smallTyCell])).elim
    · exact ⟨Sum.inl (Sum.inl ⟨t, h⟩), rfl⟩
    · exact h.elim
    · exact ⟨Sum.inl (Sum.inr (some v)), rfl⟩
    all_goals exact h.elim
  · rcases z' with (⟨i, v⟩ | i | i | ⟨i, t⟩ | i | i | _ | _ | _)
    · exact ⟨Sum.inr (Sum.inl (i, Sum.inl v)), rfl⟩
    · exact ⟨Sum.inr (Sum.inl (i, Sum.inr 0)), rfl⟩
    · exact ⟨Sum.inr (Sum.inl (i, Sum.inr 1)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (i, Sum.inl t))), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (i, Sum.inr 0))), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (i, Sum.inr 1))), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr 0)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr 1)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr 2)), rfl⟩

/-- The room with `g` registers has at most the bound's size. -/
lemma card_smallRoom {g : ℕ} (hg : g ≤ candCost (Fintype.card V) k a b) :
    (smallRoom V I b k a g).card ≤ smallCells (Fintype.card V) k a b := by
  calc (smallRoom V I b k a g).card ≤
        g + (Fintype.card V + 1) + (k * (Fintype.card V + 2) + k * (a + 2) + 3) := by
        refine card_image_le.trans (le_of_eq ?_)
        simp only [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
        ring
    _ ≤ candCost (Fintype.card V) k a b + (Fintype.card V + 1) +
        (k * (Fintype.card V + 2) + k * (a + 2) + 3) :=
      Nat.add_le_add (Nat.add_le_add_right hg _) le_rfl
    _ = smallCells (Fintype.card V) k a b := by unfold smallCells; ring

/-- The cells the enumeration mentions besides the inputs lie in the room. -/
lemma smallSearchCmd_room :
    (smallWork (smallSearchCmd V I b k a)).card ≤ smallCells (Fintype.card V) k a b := by
  have uses : (smallSearchCmd V I b k a).Uses
      (SmallAllowed V I b k a (candCost (Fintype.card V) k a b)) :=
    smallSearchCmd_uses (cand_size (V := V) (I := I) b k a)
  refine (card_le_card fun z hz => ?_).trans (card_smallRoom le_rfl)
  rw [smallWork, mem_filter] at hz
  exact mem_smallRoom (uses.cells z hz.1) hz.2

/-- The enumeration of small targets with the generated candidate program on cells: the
code, the cells besides the inputs, and the run from the data, which fails exactly when
the abstract exact-size enumeration fails and otherwise carries a typed core of `k`
labels on the result cells. -/
theorem cell_smallSearch :
    let n := Fintype.card V
    (candNet V I b k a).ops.length ≤ candCost n k a b ∧
    (smallSearchCmd V I b k a).size ≤ smallCode n k a b ∧
    (smallWork (smallSearchCmd V I b k a)).card ≤ smallCells n k a b ∧
    ∀ (A : Instance V I b) (s : Store (SCell V I b k a)), s (.inl .zero) = false →
      (∀ i, s (.inl (.input (.inl i))) = fields A i) → s (smallHit V I b k a) = false →
      ∃ s' u, Runs (smallSearchCmd V I b k a) s s' u ∧
        (s' (smallHit V I b k a) = false ↔ Typed.smallSearch A.w a k = none) ∧
        (s' (smallHit V I b k a) = true → ∃ S, s' (smallHit V I b k a) = true ∧
          (∀ v, s' (.inl (.result v)) = vector S v) ∧ Typed.Core A.w a S ∧ S.card = k) ∧
        u ≤ smallTime n k a b := by
  intro n
  refine ⟨cand_size (V := V) (I := I) b k a, smallSearchCmd_size, smallSearchCmd_room,
    fun A s h0 hi hh => ?_⟩
  obtain ⟨s', u, run, iff, hsome, le⟩ :=
    smallSearchCmd_run A s (SmallLoaded.mk h0 hi) hh
  have found : s' (smallHit V I b k a) = true → ∃ S, s' (smallHit V I b k a) = true ∧
      (∀ v, s' (.inl (.result v)) = vector S v) ∧ Typed.Core A.w a S ∧ S.card = k := by
    intro h
    obtain ⟨S, FS⟩ := hsome h
    exact ⟨S, FS.hit, FS.result, FS.core, FS.card⟩
  exact ⟨s', u, run, iff, found, le⟩

end Size

/-- Where the exact-size enumeration is the recognizer, the cell enumeration decides the
recognizer exactly: for `k` the number of labels left outside the core, it fails exactly
when `Typed.recognizeCore` fails, which is when no typed core lies within the deletion
budget. -/
theorem cell_smallSearch_decides (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b a m : ℕ) (hnm : Fintype.card V ≤ 2 * a + m) :
    let n := Fintype.card V
    let k := n - m
    ∀ (A : Instance V I b) (s : Store (SCell V I b k a)), s (.inl .zero) = false →
      (∀ i, s (.inl (.input (.inl i))) = fields A i) → s (smallHit V I b k a) = false →
      ∃ s' u, Runs (smallSearchCmd V I b k a) s s' u ∧
        (s' (smallHit V I b k a) = false ↔ Typed.recognizeCore A.w a m = none) ∧
        (s' (smallHit V I b k a) = true → ∃ S, s' (smallHit V I b k a) = true ∧
          (∀ v, s' (.inl (.result v)) = vector S v) ∧ Typed.Core A.w a S ∧ S.card = n - m) ∧
        u ≤ smallTime n (n - m) a b := by
  intro n k
  refine fun A s h0 hi hh => ?_
  obtain ⟨s', u, run, iff, hsome, le⟩ :=
    smallSearchCmd_decides (V := V) (I := I) A m rfl hnm s (SmallLoaded.mk h0 hi) hh
  have found : s' (smallHit V I b k a) = true → ∃ S, s' (smallHit V I b k a) = true ∧
      (∀ v, s' (.inl (.result v)) = vector S v) ∧ Typed.Core A.w a S ∧ S.card = n - m := by
    intro h
    obtain ⟨S, FS⟩ := hsome h
    exact ⟨S, FS.hit, FS.result, FS.core, FS.card⟩
  exact ⟨s', u, run, iff, found, le⟩

/-! ### The time in a closed form -/

section Closed

/-- The levels below the `j`-th position cost the product of the level factors on the body
and one overhead per position. -/
theorem smallLevelsTime_le (n k a b j : ℕ) :
    smallLevelsTime n k a b j ≤
      (n+1)^j * (a+1)^j * (smallBodyTime n k a b + j * (7 * n + 7 * a + 16)) := by
  induction j with
  | zero => show smallBodyTime n k a b ≤ _; simp
  | succ j ih =>
    have h1 : levelTime a (smallLevelsTime n k a b j) ≤
        (a+1) * (smallLevelsTime n k a b j + (7*a+8)) := levelTime_le _ _
    have h2 : levelTime n (levelTime a (smallLevelsTime n k a b j)) ≤
        (n+1) * (levelTime a (smallLevelsTime n k a b j) + (7*n+8)) := levelTime_le _ _
    have hpow : 1 ≤ (n+1)^j * (a+1)^j :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
    have key : (n+1) * (7*n+8) ≤ (n+1) * ((a+1) * (7*n+8)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have keyC : (7*n + 7*a + 16) ≤ (n+1)^j * (a+1)^j * (7*n + 7*a + 16) :=
      (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hpow)
    have key3 : (n+1) * ((a+1) * (7*n + 7*a + 16)) ≤
        (n+1) * ((a+1) * ((n+1)^j * (a+1)^j * (7*n + 7*a + 16))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ keyC)
    have e1 : (n+1)^(j+1) * (a+1)^(j+1) = (n+1) * ((a+1) * ((n+1)^j * (a+1)^j)) := by
      rw [pow_succ, pow_succ]
      ring
    calc smallLevelsTime n k a b (j+1) = levelTime n (levelTime a (smallLevelsTime n k a b j)) := rfl
      _ ≤ (n+1) * (levelTime a (smallLevelsTime n k a b j) + (7*n+8)) := h2
      _ ≤ (n+1) * ((a+1) * (smallLevelsTime n k a b j + (7*a+8)) + (7*n+8)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _)
      _ ≤ (n+1) * ((a+1) * ((n+1)^j * (a+1)^j * (smallBodyTime n k a b + j * (7*n+7*a+16)) +
            (7*a+8)) + (7*n+8)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right ih _)) _)
      _ = (n+1) * ((a+1) * ((n+1)^j * (a+1)^j) * (smallBodyTime n k a b + j * (7*n+7*a+16))) +
          (n+1) * ((a+1) * (7*a+8)) + (n+1) * (7*n+8) := by ring
      _ ≤ (n+1) * ((a+1) * ((n+1)^j * (a+1)^j) * (smallBodyTime n k a b + j * (7*n+7*a+16))) +
          (n+1) * ((a+1) * (7*a+8)) + (n+1) * ((a+1) * (7*n+8)) :=
        Nat.add_le_add (Nat.add_le_add_left le_rfl _) key
      _ = (n+1) * ((a+1) * ((n+1)^j * (a+1)^j) * (smallBodyTime n k a b + j * (7*n+7*a+16))) +
          (n+1) * ((a+1) * (7*n + 7*a + 16)) := by ring
      _ ≤ (n+1) * ((a+1) * ((n+1)^j * (a+1)^j) * (smallBodyTime n k a b + j * (7*n+7*a+16))) +
          (n+1) * ((a+1) * ((n+1)^j * (a+1)^j * (7*n + 7*a + 16))) :=
        Nat.add_le_add_left key3 _
      _ = (n+1)^(j+1) * (a+1)^(j+1) * (smallBodyTime n k a b + (j+1) * (7*n + 7*a + 16)) := by
        rw [e1]
        ring

/-- The enumeration takes at most the product of the numbers of positions and types to the
power `k`, times the body and one overhead per position. -/
theorem smallTime_le (n k a b : ℕ) :
    smallTime n k a b ≤
      (n+1)^k * (a+1)^k * (smallBodyTime n k a b + k * (7 * n + 7 * a + 16)) :=
  smallLevelsTime_le n k a b k

/-- With at most `2a` positions, the number of candidates is at most `(n+1)^(2a) (a+1)^(2a)`,
the bound of `Typed.recognition_calls` on the exact-size case. -/
theorem smallTime_closed (n k a b : ℕ) (hk : k ≤ 2 * a) :
    smallTime n k a b ≤
      (n+1)^(2*a) * (a+1)^(2*a) * (smallBodyTime n k a b + k * (7 * n + 7 * a + 16)) :=
  (smallTime_le n k a b).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_right (by omega) hk)))

end Closed

end ATSPCore.Cells
