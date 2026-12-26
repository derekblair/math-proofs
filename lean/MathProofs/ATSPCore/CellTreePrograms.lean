import MathProofs.ATSPCore.CellTree
import MathProofs.ATSPCore.CellSearch
import MathProofs.ATSPCore.CellFront
import MathProofs.ATSPCore.CellWordEval
import MathProofs.ATSPCore.CellFallback
import MathProofs.ATSPCore.CellDispatch
import MathProofs.ATSPCore.TypedGuessSearch
import MathProofs.ATSPCore.TypedSmallSearch

/-! Construction bounds for the cell commands. Each of the seven cell commands
has at most as many nodes as its proved code bound, no loop bound above a
width of its dimensions, and is laid out within a room bound given by its
dimensions (`LaidOut`): it lies in a room of at most that many cells, and is
constructed there from the blueprint of its nodes within the time of that
bound, so the written image determines it. The room of a command is the union
of a set holding its input cells with the command's own cells; its size is the
number of its inputs and the proved bound on the cells it mentions besides
them (`search_room`, `front_room`, `eval_room`, `fall_room`, `recover_room`,
`guessSearchCmd_room`, `smallSearchCmd_room`). The commands without loops are
recognised by `Cmd.Flat`, and the loop bounds of the seven commands are
bounded by `Cmd.top`. The equality decisions of the cell types are named once,
so that the cells of a command are the same finite set in its size bound, in
its room and in its construction. -/
namespace ATSPCore.Build
open Finset Circuit ATSPCore.Meter
open ATSPCore.Cells

section Cells
variable {X V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

open scoped Circuit.GuessSlot

/- The equality decisions of the cell types that had none: the cells of the
recognition search, the auxiliary cells of the decoding and the flags of the
two typed enumerations. -/
deriving instance DecidableEq for Cells.Slot, Cells.Aux, Cells.GuessAux, Cells.SmallAux

set_option synthInstance.maxSize 4096 in
/-- The equality decision of the cells of the front end. -/
instance (b : ℕ) : DecidableEq (Cells.Cell V I b) := by infer_instance

set_option synthInstance.maxSize 4096 in
/-- The equality decision of the cells of the guess search: the guess cells
are decided through their indices. -/
instance (b a : ℕ) : DecidableEq (Cells.GCell V I b a) := by infer_instance

set_option synthInstance.maxSize 4096 in
/-- The equality decision of the cells of the enumeration of small targets. -/
instance (b k a : ℕ) : DecidableEq (Cells.SCell V I b k a) := by infer_instance

set_option synthInstance.maxSize 4096 in
/-- The equality decision of the cells of the recovery. -/
instance (b e : ℕ) : DecidableEq (Cells.RunCell V I b e) := by infer_instance

end Cells

/-! ### The input cells of the commands
Each is a finite set of cells holding every input the command may read,
within its word lengths where it has them, with the bound on its size. -/

section Inputs

/-- The data cells of the recognition search. -/
def searchInputs (X V : Type) [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] :
    Finset (Slot X V) := Finset.univ.image Slot.input

/-- There are as many data cells as data. -/
lemma card_searchInputs (X V : Type) [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V] :
    (searchInputs X V).card ≤ Fintype.card X :=
  card_image_le

/-- The cells holding the inputs of the front end: the data, the depth word
and the budget word. -/
def frontInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] (b J K : ℕ) :
    Finset (Cell V I b) :=
  (Finset.univ.image fun i : Address V I b => Sum.inl (.input i)) ∪
    (Finset.univ.image fun j : Fin J => Sum.inr (Aux.depth (O := Emit.Outlet V I b) (j : ℕ))) ∪
    Finset.univ.image fun j : Fin K => Sum.inr (Aux.budget (O := Emit.Outlet V I b) (j : ℕ))

/-- The input cells of the front end are the data, the `J` cells of the depth
word and the `K` cells of the budget word. -/
lemma card_frontInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (b J K : ℕ) :
    (frontInputs V I b J K).card ≤ inputBits (Fintype.card V) (Fintype.card I) b + J + K := by
  have h1 : (Finset.univ.image fun i : Address V I b =>
      (Sum.inl (Slot.input (X := Address V I b) i) : Cell V I b)).card ≤
      inputBits (Fintype.card V) (Fintype.card I) b :=
    le_trans card_image_le (fields_count V I b).le
  have h2 : (Finset.univ.image fun j : Fin J =>
      (Sum.inr (Aux.depth (O := Emit.Outlet V I b) (j : ℕ)) : Cell V I b)).card ≤ J :=
    le_trans card_image_le (Fintype.card_fin J).le
  have h3 : (Finset.univ.image fun j : Fin K =>
      (Sum.inr (Aux.budget (O := Emit.Outlet V I b) (j : ℕ)) : Cell V I b)).card ≤ K :=
    le_trans card_image_le (Fintype.card_fin K).le
  have u0 := card_union_le (s := Finset.univ.image fun i : Address V I b =>
      (Sum.inl (Slot.input (X := Address V I b) i) : Cell V I b))
    (t := Finset.univ.image fun j : Fin J => (Sum.inr (Aux.depth (O := Emit.Outlet V I b) (j : ℕ)) : Cell V I b))
  have u1 := card_union_le (s := Finset.univ.image fun j : Fin J =>
      (Sum.inr (Aux.depth (O := Emit.Outlet V I b) (j : ℕ)) : Cell V I b))
    (t := Finset.univ.image fun j : Fin K => (Sum.inr (Aux.budget (O := Emit.Outlet V I b) (j : ℕ)) : Cell V I b))
  have u2 := card_union_le (s := (Finset.univ.image fun i : Address V I b =>
      (Sum.inl (Slot.input (X := Address V I b) i) : Cell V I b)) ∪
      Finset.univ.image fun j : Fin J => (Sum.inr (Aux.depth (O := Emit.Outlet V I b) (j : ℕ)) : Cell V I b))
    (t := Finset.univ.image fun j : Fin K => (Sum.inr (Aux.budget (O := Emit.Outlet V I b) (j : ℕ)) : Cell V I b))
  exact le_trans u2 (by omega)

/-- The price table: one cell per entry and lane. -/
def evalInputs (V Q : Type) [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] (b : ℕ) :
    Finset (WordCell V Q b) :=
  Finset.univ.image fun e : Q × V × Q × Circuit.Lane b =>
    WordCell.table e.1 e.2.1 e.2.2.1 e.2.2.2

/-- There are as many table cells as entries and lanes. -/
lemma card_evalInputs (V Q : Type) [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (b : ℕ) :
    (evalInputs V Q b).card ≤ Fintype.card Q * Fintype.card V * Fintype.card Q * (b + 2) := by
  calc _ ≤ Fintype.card (Q × V × Q × Circuit.Lane b) := card_image_le
    _ = _ := by simp only [Fintype.card_prod, card_lane]; ring

/-- The prices: one cell per arc and price digit. -/
def fallInputs (V : Type) [Fintype V] [DecidableEq V] (b e : ℕ) : Finset (FallCell V b e) :=
  Finset.univ.image fun p : V × V × Fin (b + 1) => FallCell.price p.1 p.2.1 p.2.2

/-- There are as many price cells as arcs and digits. -/
lemma card_fallInputs (V : Type) [Fintype V] [DecidableEq V] (b e : ℕ) :
    (fallInputs V b e).card ≤ Fintype.card V * Fintype.card V * (b + 1) := by
  calc _ ≤ Fintype.card (V × V × Fin (b + 1)) := card_image_le
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- The cells holding the inputs of the recovery: those of the front end. -/
def recoverInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (b e J K : ℕ) : Finset (RunCell V I b e) :=
  (frontInputs V I b J K).image Sum.inl

/-- The input cells of the recovery are those of the front end. -/
lemma card_recoverInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (b e J K : ℕ) :
    (recoverInputs V I b e J K).card ≤ inputBits (Fintype.card V) (Fintype.card I) b + J + K :=
  le_trans card_image_le (card_frontInputs V I b J K)

open scoped Circuit.GuessSlot in
/-- The input cells of the guess search: the data and the guess cells. -/
def guessInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] (b a : ℕ) :
    Finset (GCell V I b a) :=
  Finset.univ.image fun i : Address V I b ⊕ Circuit.GuessSlot V a =>
    (Sum.inl (Slot.input i) : GCell V I b a)

open scoped Circuit.GuessSlot in
/-- The input cells of the guess search are the `inputBits` data cells and
the `2n + a(n²+1)` guess cells. -/
lemma card_guessInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (b a : ℕ) :
    (guessInputs V I b a).card ≤
      inputBits (Fintype.card V) (Fintype.card I) b +
        (2 * Fintype.card V + a * (Fintype.card V * Fintype.card V + 1)) := by
  calc _ ≤ Fintype.card (Address V I b ⊕ Circuit.GuessSlot V a) := card_image_le
    _ = _ := by rw [Fintype.card_sum, fields_count, Circuit.GuessSlot.card]

/-- The input cells of the enumeration of small targets: the inputs of the
candidate program. -/
def smallInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (b k a : ℕ) : Finset (SCell V I b k a) :=
  Finset.univ.image (smallIn V I b k a)

/-- The input cells of the enumeration are the `inputBits` data cells, the
`k n` cells of the positions and the `k a` cells of the types. -/
lemma card_smallInputs (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (b k a : ℕ) :
    (smallInputs V I b k a).card ≤
      inputBits (Fintype.card V) (Fintype.card I) b + (k * Fintype.card V + k * a) :=
  le_trans card_image_le (card_candPin (V := V) (I := I) b k a).le

end Inputs

variable {A : Type} [DecidableEq A]


end ATSPCore.Build

namespace ATSPCore.Cells
variable {A α V : Type}

/- The commands without loops among the counters, the decoding and the word:
rows, shifts, binary words, selections, scalar blocks, counts and halves. -/
section Commands

theorem Cmd.Flat.clearRow (row : ℕ → A) (n : ℕ) : (clearRow row n).Flat := .each fun _ _ => .put _ _

theorem Cmd.Flat.shift (row : ℕ → A) (carry w : A) (i : ℕ) : (ATSPCore.Cells.shiftAt row carry w i).Flat := by
  unfold ATSPCore.Cells.shiftAt
  split
  · exact .gate _ _ _ _
  split
  · exact .copy _ _
  · exact .seq (.gate _ _ _ _) (.gate _ _ _ _)

theorem Cmd.Flat.shiftDown (row : ℕ → A) (carry w : A) : ∀ k, (shiftDown row carry w k).Flat
  | 0 => .nop
  | k + 1 => .seq (shift row carry w k) (shiftDown row carry w k)

theorem Cmd.Flat.binaryCmd (row : ℕ → A) (carry : A) (n : ℕ) : ∀ ws, (binaryCmd row carry n ws).Flat
  | [] => .clearRow row n
  | w :: ws => .seq (binaryCmd row carry n ws) (shiftDown row carry w n)

/-- The top of a chain of tests is the top of its bodies. -/
theorem Cmd.top_pickCmd (row : ℕ → A) (body : ℕ → Cmd A) (i k : ℕ) {t : ℕ} (h : ∀ j, (body j).top ≤ t) :
    (pickCmd row body i k).top ≤ t := by
  induction k generalizing i with
  | zero => exact h i
  | succ k ih => exact max_le (ih (i + 1)) (h i)

theorem Cmd.Flat.orPairs (acc : A) (l : List α) (a d : α → A) (t : A) : (orPairs acc l a d t).Flat :=
  .seq (.put _ _) (.each fun _ _ => .seq (.gate _ _ _ _) (.gate _ _ _ _))

theorem Cmd.Flat.unitCmd {b : ℕ} (zero : A) (reg : ℕ → A) (c : Circuit.UnitNet b)
    (x y out : Circuit.Lane b → A) : (unitCmd zero reg c x y out).Flat :=
  .net _ _ zero _ reg c _ out

theorem Cmd.Flat.copyScalar {b : ℕ} (x out : Circuit.Lane b → A) : (copyScalar x out).Flat :=
  .each fun _ _ => .copy _ _

theorem Cmd.Flat.clearScalar {b : ℕ} (out : Circuit.Lane b → A) : (clearScalar out).Flat :=
  .each fun _ _ => .put _ _

theorem Cmd.Flat.tickStep (mask sub : V → A) (carry t u : A) (v : V) : (tickStep mask sub carry t u v).Flat :=
  .seq (.gate _ _ _ _) (.seq (.gate _ _ _ _) (.seq (.gate _ _ _ _) (.gate _ _ _ _)))

theorem Cmd.Flat.tickCmd (mask sub : V → A) (carry t u : A) (l : List V) :
    (tickCmd mask sub carry t u l).Flat :=
  .seq (.put _ _) (.each fun v _ => .tickStep mask sub carry t u v)

theorem Cmd.Flat.bump (row : ℕ → A) (t w : A) (i : ℕ) : (bumpAt row t w i).Flat := by
  unfold bumpAt
  split
  · exact .gate _ _ _ _
  · exact .seq (.gate _ _ _ _) (.gate _ _ _ _)

theorem Cmd.Flat.bumpDown (row : ℕ → A) (t w : A) : ∀ k, (bumpDown row t w k).Flat
  | 0 => .nop
  | k + 1 => .seq (bump row t w k) (bumpDown row t w k)

theorem Cmd.Flat.countCmd (row : ℕ → A) (t : A) (k : ℕ) (l : List V) (bit : V → A) :
    (countCmd row t k l bit).Flat :=
  .seq (.clearRow row k) (.each fun _ _ => .bumpDown row t _ k)

theorem Cmd.Flat.halfCmd (ok t : A) (low high : ℕ → A) (n : ℕ) : (halfCmd ok t low high n).Flat :=
  .seq (.put _ _) (.each fun _ _ => .seq (.gate _ _ _ _) (.gate _ _ _ _))

end Commands

end ATSPCore.Cells

namespace ATSPCore.Build
open Finset Circuit ATSPCore.Cells ATSPCore.Meter
open scoped Classical

variable {A : Type} [DecidableEq A]

/-- One above a number is below its power of two. -/
lemma top_le_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  have h : m < 2 ^ m := Nat.lt_two_pow_self
  omega

/-- Two above the square of a number is at least one above the number. -/
lemma guess_top_bound (n : ℕ) : n + 1 ≤ n * n + 2 := by
  have h : n ≤ n * n := by
    rcases Nat.eq_zero_or_pos n with e | h
    · subst e
      exact Nat.le_refl _
    · exact Nat.le_mul_of_pos_right n h
  omega

/-- The node bound of the recognition search: one level per depth, the search
in a level, and the shared cells. -/
def searchCode (n g d : ℕ) : ℕ := (d + 1) * (2 * g + 24 * n + 43) + 2 * n + 4

/-- The node bound of the midpoint evaluator at depth `j`: `2 ^ j` times the
size of a depth. -/
def evalCode (Nv Nq b n j : ℕ) : ℕ :=
  2 ^ j * (leafSize Nv Nq b + nodeSize Nv Nq b n)

/-- The width of the loop bounds of the evaluator: the states and the letters. -/
def evalWidth (R n : ℕ) : ℕ := max R (n + 1)

/-- The width of the loop bounds of the recovery: the labels, the states, the
letters and the width of the kits. -/
def recoverWidth (n R v : ℕ) : ℕ := max (max R (n + 1)) (max n v)

section Search
variable {X V : Type} [Fintype V] [DecidableEq V] {c : Net (X ⊕ V) V} [DecidableEq X] {d g : ℕ}
  (o : Emit.Order V)

omit [DecidableEq V] [DecidableEq X] in
/-- The recognition search keeps its node bound. -/
lemma search_size (hg : c.ops.length ≤ g) (d : ℕ) :
    (searchCmd o c d).size ≤ searchCode (Fintype.card V) g d := by
  have h2 : 2 * c.ops.length + 24 * Fintype.card V + 43 ≤ 2 * g + 24 * Fintype.card V + 43 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hg) _) _
  have hb : (d + 1) * (2 * c.ops.length + 24 * Fintype.card V + 43) + 2 * Fintype.card V + 4 ≤
      searchCode (Fintype.card V) g d :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ h2) le_rfl) 4
  exact (search_code o c d).trans hb

end Search

section EvalSize
variable {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ} (ov : Emit.Order V)
  (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)

omit [DecidableEq V] [DecidableEq Q] in
/-- The midpoint evaluator keeps its node bound. -/
lemma eval_size (j : ℕ) :
    (evalCmd ov oq c n j).size ≤ evalCode ov.items.length oq.items.length b n j := by
  have h := size_eval ov oq c n j
  unfold evalCode
  omega

end EvalSize

/-! ### The loop bounds of the recognition search -/

section Search
variable {X V : Type} [Fintype V] {c : Net (X ⊕ V) V} {d g : ℕ} (o : Emit.Order V)

lemma fireAt_top (j : ℕ) : (fireAt o c j).top = 0 := Cmd.top_net _ _ _ _ _ _ _ _

lemma reportAt_top (j : ℕ) : (reportAt (X := X) o j).top = 0 := by
  have he : (each (A := Slot X V) o.items fun v => copy (Slot.mask (X := X) j v) (Slot.result v)).top =
      0 := Cmd.top_each_flat fun v => rfl
  simp only [reportAt, Cmd.top, (Cmd.Flat.put true (A := Slot X V) Slot.found).top, he, Nat.zero_max]

lemma goAt_top (j : ℕ) : (goAt (X := X) o j).top = 0 := by
  simp only [goAt, Cmd.top, Cmd.top_orInto, Nat.max_zero]

lemma pickAt_top (j : ℕ) : (pickAt (X := X) o j).top = 0 := by
  have he : (each (A := Slot X V) o.items fun v => Cmd.seq
      (Cmd.gate (fun p q => p && !q) (Slot.wait (X := X) j v) (Slot.seen j) (Slot.cur j v))
      (Cmd.gate (· || ·) (Slot.seen j) (Slot.wait j v) (Slot.seen j))).top = 0 :=
    Cmd.top_each_flat fun v => rfl
  simp only [pickAt, Cmd.top, (Cmd.Flat.put false (Slot.seen (X := X) j)).top, he, Nat.zero_max]

lemma stepAt_top (j : ℕ) (child : Cmd (Slot X V)) : (stepAt o j child).top = child.top := by
  have h1 : (each (A := Slot X V) o.items fun v => Cmd.gate (· && ·) (Slot.cur (X := X) (j + 1) v)
      (Slot.out (j + 1) v) (Slot.both (j + 1) v)).top = 0 := Cmd.top_each_flat fun v => rfl
  have h2 : (each (A := Slot X V) o.items fun v => Cmd.gate (fun p q => p && !q) (Slot.wait (X := X) (j + 1) v)
      (Slot.cur (j + 1) v) (Slot.wait (j + 1) v)).top = 0 := Cmd.top_each_flat fun v => rfl
  have h3 : (each (A := Slot X V) o.items fun v => Cmd.gate (fun p q => p && !q) (Slot.mask (X := X) (j + 1) v)
      (Slot.cur (j + 1) v) (Slot.mask j v)).top = 0 := Cmd.top_each_flat fun v => rfl
  simp only [stepAt, Cmd.top, pickAt_top, goAt_top, Cmd.top_orInto, h1, h2, h3, Nat.zero_max, Nat.max_zero]

lemma scanAt_top (j : ℕ) (child : Cmd (Slot X V)) :
    (scanAt o j child).top = max (o.items.length + 1) child.top := by
  have h1 : (each (A := Slot X V) o.items fun v => put true (Slot.wait (X := X) (j + 1) v)).top = 0 :=
    Cmd.top_each_flat fun v => rfl
  simp only [scanAt, Cmd.top, goAt_top, stepAt_top, h1, Nat.zero_max]

lemma nodeAt_top (j : ℕ) (next : Cmd (Slot X V)) : (nodeAt o c j next).top = next.top := by
  simp only [nodeAt, Cmd.top, fireAt_top, reportAt_top, Cmd.top_orInto, Nat.zero_max, Nat.max_zero]

/-- The search at depth `j` has no loop bound above the label count. -/
lemma levelAt_top (j : ℕ) : (levelAt (X := X) o c j).top ≤ Fintype.card V + 1 := by
  induction j with
  | zero =>
      simp only [levelAt, nodeAt_top, Cmd.top]
      exact Nat.zero_le _
  | succ j ih =>
      rw [levelAt, nodeAt_top, scanAt_top, o.count]
      exact max_le (le_refl _) ih

/-- The recognition search has no loop bound above the label count. -/
theorem search_top (d : ℕ) : (searchCmd (X := X) o c d).top ≤ Fintype.card V + 1 := by
  have h1 : (each (A := Slot X V) o.items fun v => put true (Slot.mask (X := X) d v)).top = 0 :=
    Cmd.top_each_flat fun v => rfl
  simp only [searchCmd, Cmd.top, (Cmd.Flat.put false (A := Slot X V) Slot.found).top, h1, Nat.zero_max]
  exact levelAt_top o d

end Search

/-! ### The loop bounds of the front end -/

section Front
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b : ℕ)

omit [DecidableEq I] in
/-- The search selected by the decoded depth and budget: one recognition search. -/
lemma searchAt_top (o : Emit.Order V) (t d : ℕ) : (searchAt V I b o t d).top ≤ Fintype.card V + 1 := by
  simp only [searchAt, Cmd.top_rename]
  exact search_top (c := oracleNet V I b t) o d

omit [DecidableEq I] in
/-- The chains of tests add no loop bound. -/
lemma selectCmd_top (o : Emit.Order V) : (selectCmd V I b o).top ≤ Fintype.card V + 1 :=
  Cmd.top_pickCmd _ _ _ _ fun t => Cmd.top_pickCmd _ _ _ _ fun d => searchAt_top V I b o t d

omit [DecidableEq I] in
lemma detectCmd_top : (detectCmd V I b).top = 0 := Cmd.top_net _ _ _ _ _ _ _ _

lemma wireCmd_top : (wireCmd V I b).top = 0 := Cmd.top_net _ _ _ _ _ _ _ _

/-- The front end has no loop bound above the label count. -/
theorem front_top (o : Emit.Order V) (J K : ℕ) : (frontCmd V I b o J K).top ≤ Fintype.card V + 1 := by
  have h1 := (Cmd.Flat.binaryCmd (A := Cell V I b) (fun i => (Sum.inr (Aux.depthRow i) : Cell V I b))
    (Sum.inr Aux.carry) (Fintype.card V - 1) (depthWord V I b J)).top
  have h2 := (Cmd.Flat.binaryCmd (A := Cell V I b) (fun i => (Sum.inr (Aux.budgetRow i) : Cell V I b))
    (Sum.inr Aux.carry) (Fintype.card V) (budgetWord V I b K)).top
  simp only [frontCmd, Cmd.top, h1, h2, detectCmd_top, wireCmd_top, Nat.zero_max, Nat.max_zero]
  exact selectCmd_top V I b o

end Front

/-! ### The loop bounds of the midpoint evaluator -/

section Eval
variable {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ} (ov : Emit.Order V)
  (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)

/-- The largest loop bound of the evaluator: the states of a depth and the
subsets of the mask, plus one. -/
def evalTop (R n : ℕ) : ℕ := max (R + 1) (2 ^ n + 1)

omit [Fintype V] [DecidableEq V] [DecidableEq Q] in
lemma fetch_top (v : V) : (fetchCmd (b := b) oq v).top = 0 := by
  have h1 : (each (A := WordCell V Q b) (oq.items ×ˢ lanes b) fun p =>
      orPairs (WordCell.row (b := b) p.1 p.2) oq.items (WordCell.src 0)
        (fun x => WordCell.table x v p.1 p.2) WordCell.t).top = 0 :=
    Cmd.top_each_flat fun p => (Cmd.Flat.orPairs _ _ _ _ _).top
  have h2 : (each (A := WordCell V Q b) (lanes b) fun l =>
      orPairs (WordCell.op (b := b) l) oq.items (WordCell.dst 0) (fun y => WordCell.row y l) WordCell.t).top = 0 :=
    Cmd.top_each_flat fun l => (Cmd.Flat.orPairs _ _ _ _ _).top
  simp only [fetchCmd, Cmd.top, h1, h2, Nat.zero_max]

omit [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] in
lemma min_top (j : ℕ) (x out : Circuit.Lane b → WordCell V Q b) : (minCmd c j x out).top = 0 := by
  have h1 := (Cmd.Flat.unitCmd (A := WordCell V Q b) WordCell.zero WordCell.reg c.least
    (WordCell.res (b := b) j) x out).top
  have h2 := (Cmd.Flat.copyScalar (A := WordCell V Q b) out (WordCell.res j)).top
  simp only [minCmd, Cmd.top, h1, h2, Nat.zero_max]

omit [DecidableEq V] [DecidableEq Q] in
lemma leaf_top : (leafCmd ov oq c).top = 0 := by
  have h1 := (Cmd.Flat.orInto (A := WordCell V Q b) WordCell.any ov.items (WordCell.mask (b := b) 0)).top
  have h2 := (Cmd.Flat.orPairs (A := WordCell V Q b) WordCell.same oq.items (WordCell.src (b := b) 0)
    (WordCell.dst 0) WordCell.t).top
  have h3 := (Cmd.Flat.clearScalar (A := WordCell V Q b) (WordCell.res (b := b) 0)).top
  have h4 : (each (A := WordCell V Q b) ov.items fun v => Cmd.test (WordCell.mask (b := b) 0 v)
      (Cmd.seq (fetchCmd (b := b) oq v) (minCmd c 0 WordCell.op WordCell.tmp)) Cmd.nop).top = 0 :=
    Cmd.top_each_flat fun v => by
      simp only [Cmd.top, fetch_top (b := b) oq v, min_top c 0 WordCell.op WordCell.tmp, Nat.max_zero]
  simp only [leafCmd, Cmd.top, h1, h2, h3, h4, Nat.max_zero]

omit [Fintype V] [DecidableEq V] [DecidableEq Q] in
lemma first_top (j : ℕ) : (firstCmd (V := V) (b := b) oq (j + 1)).top = 0 := by
  have h1 : (each (A := WordCell V Q b) oq.items fun z => Cmd.seq
      (Cmd.gate (fun p q => p && !q) (WordCell.wait (b := b) (j + 1) z) WordCell.seen (WordCell.cur (j + 1) z))
      (Cmd.gate (· || ·) WordCell.seen (WordCell.wait (j + 1) z) WordCell.seen)).top = 0 :=
    Cmd.top_each_flat fun z => rfl
  simp only [firstCmd, Cmd.top, h1, (Cmd.Flat.put false (WordCell.seen (V := V) (Q := Q) (b := b))).top,
    Nat.zero_max]

omit [DecidableEq V] [DecidableEq Q] in
lemma left_top (j : ℕ) : (leftCmd (b := b) ov oq j).top = 0 := by
  have h1 : (each (A := WordCell V Q b) ov.items fun v =>
      copy (WordCell.sub (b := b) (j + 1) v) (WordCell.mask j v)).top = 0 := Cmd.top_each_flat fun v => rfl
  have h2 : (each (A := WordCell V Q b) oq.items fun q =>
      copy (WordCell.src (b := b) (j + 1) q) (WordCell.src j q)).top = 0 := Cmd.top_each_flat fun q => rfl
  have h3 : (each (A := WordCell V Q b) oq.items fun q =>
      copy (WordCell.cur (b := b) (j + 1) q) (WordCell.dst j q)).top = 0 := Cmd.top_each_flat fun q => rfl
  simp only [leftCmd, Cmd.top, h1, h2, h3, Nat.zero_max]

omit [DecidableEq V] [DecidableEq Q] in
lemma right_top (j : ℕ) : (rightCmd (b := b) ov oq j).top = 0 := by
  have h1 : (each (A := WordCell V Q b) ov.items fun v => Cmd.gate (fun p q => p && !q)
      (WordCell.mask (b := b) (j + 1) v) (WordCell.sub (j + 1) v) (WordCell.mask j v)).top = 0 :=
    Cmd.top_each_flat fun v => rfl
  have h2 : (each (A := WordCell V Q b) oq.items fun q =>
      copy (WordCell.cur (b := b) (j + 1) q) (WordCell.src j q)).top = 0 := Cmd.top_each_flat fun q => rfl
  have h3 : (each (A := WordCell V Q b) oq.items fun q =>
      copy (WordCell.dst (b := b) (j + 1) q) (WordCell.dst j q)).top = 0 := Cmd.top_each_flat fun q => rfl
  simp only [rightCmd, Cmd.top, h1, h2, h3, Nat.zero_max]

omit [DecidableEq V] [DecidableEq Q] in
lemma midStep_top (j : ℕ) (child : Cmd (WordCell V Q b)) : (midStep ov oq c j child).top = child.top := by
  have h1 : (each (A := WordCell V Q b) oq.items fun z => Cmd.gate (fun p q => p && !q)
      (WordCell.wait (b := b) (j + 1) z) (WordCell.cur (j + 1) z) (WordCell.wait (j + 1) z)).top = 0 :=
    Cmd.top_each_flat fun z => rfl
  have h2 := (Cmd.Flat.copyScalar (A := WordCell V Q b) (WordCell.res (b := b) j) (WordCell.first (j + 1))).top
  have h3 := (Cmd.Flat.unitCmd (A := WordCell V Q b) WordCell.zero WordCell.reg c.plus
    (WordCell.first (b := b) (j + 1)) (WordCell.res j) WordCell.tmp).top
  have h4 := (Cmd.Flat.orInto (A := WordCell V Q b) (WordCell.go (b := b) (j + 1)) oq.items
    (WordCell.wait (j + 1))).top
  simp only [midStep, Cmd.top, first_top, left_top, right_top, min_top, h1, h2, h3, h4, Nat.zero_max, Nat.max_zero,
    Nat.max_self]

omit [DecidableEq V] [DecidableEq Q] in
lemma midLoop_top (j : ℕ) (child : Cmd (WordCell V Q b)) :
    (midLoop ov oq c j child).top = max (oq.items.length + 1) child.top := by
  have h1 : (each (A := WordCell V Q b) oq.items fun z => put true (WordCell.wait (b := b) (j + 1) z)).top = 0 :=
    Cmd.top_each_flat fun z => rfl
  simp only [midLoop, Cmd.top, midStep_top, h1, Cmd.top_orInto, Nat.zero_max]

omit [DecidableEq V] [DecidableEq Q] in
lemma subsetStep_top (j : ℕ) (child : Cmd (WordCell V Q b)) :
    (subsetStep ov oq c n j child).top = max (oq.items.length + 1) child.top := by
  have h1 := (Cmd.Flat.countCmd (A := WordCell V Q b) (WordCell.below (b := b) (j + 1)) WordCell.t n ov.items
    (WordCell.sub (j + 1))).top
  have h2 := (Cmd.Flat.halfCmd (A := WordCell V Q b) WordCell.ok WordCell.t (WordCell.below (j + 1))
    (WordCell.size (b := b) (j + 1)) n).top
  have h3 := (Cmd.Flat.tickCmd (A := WordCell V Q b) (WordCell.mask (b := b) (j + 1)) (WordCell.sub (j + 1))
    WordCell.carry WordCell.t WordCell.u ov.items).top
  simp only [subsetStep, Cmd.top, h1, h2, h3, midLoop_top, Nat.zero_max, Nat.max_zero]

omit [DecidableEq V] [DecidableEq Q] in
lemma node_top (j : ℕ) (child : Cmd (WordCell V Q b)) :
    (nodeCmd ov oq c n j child).top = max (2 ^ n + 1) (max (oq.items.length + 1) child.top) := by
  have h1 := (Cmd.Flat.clearScalar (A := WordCell V Q b) (WordCell.res (b := b) (j + 1))).top
  have h2 := (Cmd.Flat.countCmd (A := WordCell V Q b) (WordCell.size (b := b) (j + 1)) WordCell.t (2 * n) ov.items
    (WordCell.mask (j + 1))).top
  have h3 : (each (A := WordCell V Q b) ov.items fun v => put false (WordCell.sub (b := b) (j + 1) v)).top = 0 :=
    Cmd.top_each_flat fun v => rfl
  have h4 := (Cmd.Flat.put true (WordCell.more (V := V) (Q := Q) (b := b) (j + 1))).top
  simp only [nodeCmd, Cmd.top, h1, h2, h3, h4, subsetStep_top, Nat.zero_max]

omit [DecidableEq V] [DecidableEq Q] in
/-- The evaluator of depth `j` has no loop bound above the states of a depth
and the subsets of the mask. -/
theorem eval_top (j : ℕ) : (evalCmd ov oq c n j).top ≤ evalTop oq.items.length n := by
  induction j with
  | zero =>
      simp only [evalCmd, leaf_top, evalTop]
      exact Nat.zero_le _
  | succ j ih =>
      rw [evalCmd, node_top, evalTop]
      exact max_le (le_max_right _ _) (max_le (le_max_left _ _) ih)

end Eval

lemma eval_top_le (R n : ℕ) : evalTop R n ≤ 2 ^ evalWidth R n := by
  unfold evalTop evalWidth
  have h1 : R + 1 ≤ 2 ^ max R (n + 1) :=
    le_trans (top_le_pow R) (Nat.pow_le_pow_right (by omega) (le_max_left R (n + 1)))
  have h2 : 2 ^ n + 1 ≤ 2 ^ max R (n + 1) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (le_max_right R (n + 1)))
    have h : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
    omega
  exact max_le h1 h2


/-! ### The loop bounds of the fallback -/

section Fall
variable {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : Emit.Order V) (c : Arithmetic e) (n : ℕ)

lemma table_top : (tableCmd (V := V) (b := b) (e := e) ov).top = 0 :=
  Cmd.top_each_flat fun _ => rfl

omit [Fintype V] [DecidableEq V] in
lemma close_top (v a : V) : (closeCmd (V := V) (b := b) (e := e) v a).top = 0 :=
  Cmd.top_each_flat fun _ => rfl

lemma args_top (j : ℕ) (a v : V) : (argsCmd (V := V) (b := b) (e := e) ov j a v).top = 0 := by
  have h1 : (each (A := FallCell V b e) ov.items fun u => Cmd.gate (fun _ _ => decide (u ≠ a))
      (FallCell.word (WordCell.mask (V := V) (Q := V) (b := e) j u))
      (FallCell.word (WordCell.mask j u)) (FallCell.word (WordCell.mask j u))).top = 0 :=
    Cmd.top_each_flat fun u => rfl
  have h2 : (each (A := FallCell V b e) ov.items fun q => Cmd.gate (fun _ _ => decide (q = a))
      (FallCell.word (WordCell.src (V := V) (Q := V) (b := e) j q))
      (FallCell.word (WordCell.src j q)) (FallCell.word (WordCell.src j q))).top = 0 :=
    Cmd.top_each_flat fun q => rfl
  have h3 : (each (A := FallCell V b e) ov.items fun q => Cmd.gate (fun _ _ => decide (q = v))
      (FallCell.word (WordCell.dst (V := V) (Q := V) (b := e) j q))
      (FallCell.word (WordCell.dst j q)) (FallCell.word (WordCell.dst j q))).top = 0 :=
    Cmd.top_each_flat fun q => rfl
  simp only [argsCmd, Cmd.top, h1, h2, h3, Nat.zero_max]

omit [Fintype V] [DecidableEq V] in
lemma fallUnit_top (u : UnitNet e) (x y out : Circuit.Lane e → FallCell V b e) :
    (fallUnit (V := V) (b := b) (e := e) u x y out).top = 0 :=
  (Cmd.Flat.unitCmd (A := FallCell V b e) _ _ u x y out).top

/-- One guessed predecessor has the loop bounds of the evaluator. -/
lemma guess_top (j : ℕ) (a v : V) :
    (guessCmd (V := V) (b := b) (e := e) ov c n j a v).top = (evalCmd ov ov c n j).top := by
  simp only [guessCmd, Cmd.top, args_top, close_top, fallUnit_top, Cmd.top_rename,
    (Cmd.Flat.copyScalar (A := FallCell V b e) FallCell.out FallCell.best).top, Nat.zero_max, Nat.max_zero]

/-- The fallback has no loop bound above those of the evaluator. -/
theorem fall_top (j : ℕ) (a : V) :
    (fallCmd (V := V) (b := b) (e := e) ov c n j a).top ≤ (evalCmd ov ov c n j).top := by
  have h1 : (each (A := FallCell V b e) ov.items fun v => if v = a then Cmd.nop
      else guessCmd ov c n j a v).top ≤ (evalCmd ov ov c n j).top := by
    refine Cmd.top_each fun v hv => ?_
    split
    · exact Nat.zero_le _
    · exact le_of_eq (guess_top ov c n j a v)
  simp only [fallCmd, Cmd.top, table_top, (Cmd.Flat.clearScalar (A := FallCell V b e) FallCell.best).top,
    Nat.zero_max]
  exact h1

end Fall

/-! ### The loop bounds of the recovery -/

section Recover
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b e : ℕ)

omit [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
lemma tally_top (o : Emit.Order V) : (tallyCmd (V := V) (I := I) (b := b) (e := e) o).top = 0 :=
  (Cmd.Flat.countCmd (A := RunCell V I b e) _ _ _ _ _).top

omit [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
lemma flag_top : (flagCmd V I b e).top = 0 :=
  le_antisymm (Cmd.top_pickCmd _ _ _ _ fun _ => Cmd.top_pickCmd _ _ _ _ fun _ => le_rfl) (Nat.zero_le _)

omit [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq I] in
/-- The fallback on the first label of the order. -/
lemma fallFirst_top (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) {T : ℕ}
    (h : ∀ a, (fallCmd (b := b) o c (Fintype.card V) j a).top ≤ T) :
    (fallFirst (V := V) I (b := b) (e := e) o c j).top ≤ T := by
  unfold fallFirst
  cases o.items with
  | nil =>
      simp only [Cmd.top]
      exact Nat.zero_le _
  | cons a l =>
      simp only [Cmd.top, Cmd.top_rename,
        (Cmd.Flat.put false (fallAt (V := V) (b := b) (e := e) (FallCell.word (WordCell.zero (V := V) (Q := V) (b := e))))).top,
        Nat.zero_max]
      exact h a

omit [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq I] in
/-- The continuation has the loop bounds of the kits and of the fallback. -/
lemma continue_top (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) (opt : ℕ → Cmd (RunCell V I b e)) {T F : ℕ}
    (hT : ∀ t, (opt t).top ≤ T) (hF : ∀ a, (fallCmd (b := b) o c (Fintype.card V) j a).top ≤ F) :
    (continueCmd o c j opt).top ≤ max T F := by
  unfold continueCmd
  split
  · rename_i h
    simp only [Cmd.top, tally_top V I b e o, flag_top, Nat.zero_max]
    refine max_le (Cmd.top_pickCmd _ _ _ _ fun t => le_trans (hT t) (le_max_left T F)) ?_
    exact le_trans (fallFirst_top V I b e o c j hF) (le_max_right T F)
  · have h1 : (each (A := RunCell V I b e) (lanes e) fun l => put l.isNone
        (answerAt (V := V) (I := I) (b := b) (e := e) l)).top = 0 := Cmd.top_each_flat fun l => rfl
    simp only [h1]
    exact Nat.zero_le _

/-- The recovery has no loop bound above the label count, the kits and the
fallback. -/
theorem recover_top (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ) (opt : ℕ → Cmd (RunCell V I b e))
    {T F : ℕ} (hT : ∀ t, (opt t).top ≤ T) (hF : ∀ a, (fallCmd (b := b) o c (Fintype.card V) j a).top ≤ F) :
    (recoverCmd o J K c j opt).top ≤ max (Fintype.card V + 1) (max T F) := by
  simp only [recoverCmd, Cmd.top, Cmd.top_rename,
    (Cmd.Flat.clearScalar (A := RunCell V I b e) answerAt).top, Nat.max_zero]
  exact max_le (le_trans (front_top V I b o J K) (le_max_left _ _))
    (le_trans (continue_top V I b e o c j opt hT hF) (le_max_right _ _))

end Recover

/-! ### The loop bounds of the guess search -/

section Guess
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] (b a : ℕ)

open scoped ATSPCore.Circuit.GuessSlot in
/-- The search for one guess has no loop bound above the label count. -/
theorem guessSearchAt_top (o : Emit.Order V) (m : ℕ) :
    (guessSearchAt V I b a o m).top ≤ Fintype.card V + 1 := by
  simp only [guessSearchAt, Cmd.top, Cmd.top_rename, search_top, Nat.max_zero]

open scoped ATSPCore.Circuit.GuessSlot in
/-- The levels of the types have no loop bound above two plus the square of
the label count. -/
theorem typeLevels_top (o : Emit.Order V) (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    (typeLevels V I b a o m k hk).top ≤ Fintype.card V * Fintype.card V + 2
  | 0, _ => le_trans (guessSearchAt_top V I b a o m) (guess_top_bound _)
  | k + 1, hk => by
      show (Level.run (repsLevel V I b a ⟨k, hk⟩) (Fintype.card (Option (V × V)))
        (Emit.Enum.items (Option (V × V))) (hitCell V I b a) (typeLevels V I b a o m k (Nat.le_of_succ_le hk))).top ≤ _
      refine le_trans (Level.run_top _ _ _ _ _) ?_
      have h := typeLevels_top o m k (Nat.le_of_succ_le hk)
      simp only [Fintype.card_option, Fintype.card_prod]
      exact max_le (by omega) h

open scoped ATSPCore.Circuit.GuessSlot in
theorem secondRun_top (o : Emit.Order V) (m : ℕ) :
    (secondRun V I b a o m).top ≤ Fintype.card V * Fintype.card V + 2 := by
  refine le_trans (Level.run_top _ _ _ _ _) ?_
  have h := typeLevels_top V I b a o m a le_rfl
  exact max_le (guess_top_bound _) h

open scoped ATSPCore.Circuit.GuessSlot in
/-- The guess search has no loop bound above two plus the square of the
label count. -/
theorem guessSearchCmd_top (o : Emit.Order V) (m : ℕ) :
    (guessSearchCmd V I b a o m).top ≤ Fintype.card V * Fintype.card V + 2 := by
  refine le_trans (Level.run_top _ _ _ _ _) ?_
  have h := secondRun_top V I b a o m
  exact max_le (guess_top_bound _) h

end Guess

/-! ### The loop bounds of the enumeration of small targets -/

section Small
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] (b k a : ℕ)

/-- The body of a candidate has no loop. -/
theorem smallBody_top : (smallBody V I b k a).top = 0 := by
  simp only [smallBody, Cmd.top, Cmd.top_net, (Cmd.Flat.put true (smallHit V I b k a)).top, Nat.max_zero,
    Cmd.top]

/-- The levels below a position have no loop bound above two plus the label
count and the type count. -/
theorem smallLevels_top : ∀ (j : ℕ) (hj : j ≤ k),
    (smallLevels V I b k a j hj).top ≤ max (Fintype.card V) a + 1
  | 0, _ => by
      simp only [smallLevels, smallBody_top]
      exact Nat.zero_le _
  | j + 1, hj => by
      show (Level.run (smallPosLevel V I b k a ⟨j, hj⟩) (Fintype.card V) (Emit.Enum.items V)
        (smallHit V I b k a) (smallTyRun V I b k a ⟨j, hj⟩ (smallLevels V I b k a j (Nat.le_of_succ_le hj)))).top ≤ _
      refine le_trans (Level.run_top _ _ _ _ _) ?_
      rw [smallTyRun]
      refine max_le (by omega) ?_
      refine le_trans (Level.run_top _ _ _ _ _) ?_
      rw [Fintype.card_fin]
      have h := smallLevels_top j (Nat.le_of_succ_le hj)
      exact max_le (by omega) h

/-- The enumeration has no loop bound above two plus the label count and the
type count. -/
theorem smallSearchCmd_top : (smallSearchCmd V I b k a).top ≤ max (Fintype.card V) a + 1 :=
  smallLevels_top V I b k a k le_rfl

end Small



/-! ### The seven commands are laid out in rooms of their dimensions -/

section Laid

omit [DecidableEq A] in
/-- The cells of a command do not depend on the equality decision: membership
is the same under two decisions. -/
lemma mem_cells_congr (p : Cmd A) (i₁ i₂ : DecidableEq A) (z : A) :
    (z ∈ @Cmd.cells A i₁ p ↔ z ∈ @Cmd.cells A i₂ p) := by
  induction p with
  | nop => simp [Cmd.cells]
  | gate f a b c => simp [Cmd.cells]
  | seq p q ihp ihq => simp [Cmd.cells, Finset.mem_union, ihp, ihq]
  | test a p q ihp ihq => simp [Cmd.cells, Finset.mem_insert, ihp, ihq]
  | loop k a p ih => simp [Cmd.cells, Finset.mem_insert, ih]

omit [DecidableEq A] in
/-- Membership in a union of indexed sets is the witness statement, whatever
the equality decision that formed it. -/
lemma mem_biUnion_inst {ι C : Type} (i : DecidableEq C) (s : Finset ι) (t : ι → Finset C) (z : C) :
    z ∈ @Finset.biUnion ι C i s t ↔ ∃ a ∈ s, z ∈ t a :=
  @Finset.mem_biUnion ι C s t i z

/-- The room bound of the recognition search: the data cells, the registers,
the shared cells and one frame per depth. -/
def searchRoomBound (x n g d : ℕ) : ℕ := x + (g + n + 2 + (d + 1) * (5 * n + 4))

/-- The room bound of the front end: the data, the two words, the registers of
its largest program, the shared cells of the search, one frame per depth, the
two rows, the carry, the arcs and the ports. -/
def frontRoomBound (n a b J K : ℕ) : ℕ := (inputBits n a b + J + K) + frontCells n a b

/-- The room bound of the midpoint evaluator: the price table and its work
cells. -/
def evalRoomBound (Nv Nq b n j : ℕ) : ℕ := Nq * Nv * Nq * (b + 2) + wordCells Nv Nq b n j

/-- The room bound of the fallback for `n` letters: the prices, the cells of
the evaluator, the table and four scalar blocks. -/
def fallRoomBound (Nv b e n j : ℕ) : ℕ := Nv * Nv * (b + 1) + fallCells Nv e n j

/-- The room bound of the recovery: the inputs, the cells of the front end, of
the fallback and of the selection, and the kits, each within a room of `W`
cells. -/
def recoverRoomBound (n a b J K e j W : ℕ) : ℕ :=
  (inputBits n a b + J + K) + (frontCells n a b + fallCells n e n j + selCells n e + n * W)

/-- The room bound of the guess search on `n` labels with `i` ports of each
kind: the data, the guess cells, the registers, the shared cells and the frames
of the search, the pending cells of the levels, their flags and the hit cell. -/
def guessRoomBound (n i a b g d : ℕ) : ℕ :=
  (inputBits n i b + (2 * n + a * (n * n + 1))) + guessCells n g d a

/-- The room bound of the enumeration of small targets on `n` labels with `i`
ports of each kind: the inputs of the candidate program and its work cells. -/
def smallRoomBound (n i k a b : ℕ) : ℕ :=
  (inputBits n i b + (k * n + k * a)) + smallCells n k a b

/-! #### The recognition search -/

section SearchRoom
variable {X V : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] {c : Net (X ⊕ V) V}
  {d g : ℕ} (o : Emit.Order V)

/-- Outside its data cells, the search at depth `d` mentions at most the
registers, the shared cells and one frame per depth. -/
lemma search_outside (hg : c.ops.length ≤ g) (d : ℕ) :
    ((searchCmd o c d).cells \ searchInputs X V).card ≤
      g + Fintype.card V + 2 + (d + 1) * (5 * Fintype.card V + 4) := by
  refine (card_le_card fun z hz => ?_).trans ((search_room o c d).trans (by omega))
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
  simp only [work, mem_filter]
  exact ⟨(mem_cells_congr _ _ _ z).mp h1, fun i e => by
    subst e; exact h2 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩

/-- The recognition search: at most `searchCode` nodes, loop bounds below
`2 ^ n`, in a room of `searchRoomBound` cells: the data, the registers, the
shared cells and one frame per depth. -/
theorem laidOut_search {X V : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {c : Net (X ⊕ V) V} {d g : ℕ} (o : Emit.Order V) (hg : c.ops.length ≤ g) :
    LaidOut (searchCmd o c d) (searchRoomBound (Fintype.card X) (Fintype.card V) g d)
      (searchCode (Fintype.card V) g d) (Fintype.card V) :=
  laidOut_room _ (searchInputs X V) (Fintype.card X)
    (g + Fintype.card V + 2 + (d + 1) * (5 * Fintype.card V + 4)) (searchCode (Fintype.card V) g d)
    (Fintype.card V) (card_searchInputs X V) (search_outside o hg d) (search_size o hg d)
    (le_trans (search_top o d) (top_le_pow _))

end SearchRoom

/-! #### The front end -/

section FrontRoom
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b : ℕ)

/-- The front end mentions only the cells `FrontAllowed` allows, for any
number of registers that bounds its two circuits. -/
lemma front_uses (o : Emit.Order V) (J K R : ℕ)
    (hR : obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
      Meter.lowFee (Fintype.card V) (Fintype.card I) b + Emit.prep (Fintype.card V) (Fintype.card I) b ≤
      R) :
    (frontCmd V I b o J K).Uses (FrontAllowed V I b R J K) := by
  have l₁ := (Meter.generated_detector (V := V) (I := I) (b := b)).1
  have l₂ := Emit.wiring_length V I b
  have words₁ : ∀ w ∈ depthWord V I b J, FrontAllowed V I b R J K w := by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact j.isLt
  have words₂ : ∀ w ∈ budgetWord V I b K, FrontAllowed V I b R J K w := by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact j.isLt
  have sel : (selectCmd V I b o).Uses (FrontAllowed V I b R J K) := by
    apply uses_pick _ 0 (fun j _ hj => (show j < Fintype.card V by omega))
    intro t _ ht
    apply uses_pick _ 0 (fun j _ hj => (show j < Fintype.card V by omega))
    intro d _ hd
    exact searchAt_uses o ((Meter.monotone_gates (by omega) _ _).trans (by omega)) (by omega)
  have det : (detectCmd V I b).Uses (FrontAllowed V I b R J K) :=
    uses_net trivial (fun i => by cases i <;> trivial) (fun u hu => show u < R by omega) fun _ => trivial
  have wire : (wireCmd V I b).Uses (FrontAllowed V I b R J K) :=
    uses_net trivial (fun i => by rcases i with x|v|e|p <;> trivial)
      (fun u hu => show u < R by omega) fun _ => trivial
  exact ⟨uses_binary (fun j hj => (show j < Fintype.card V by omega)) trivial _ words₁,
    uses_binary (fun j hj => hj) trivial _ words₂, sel, trivial, ⟨det, wire⟩, trivial⟩

omit [Emit.Enum V] [Emit.Enum I] in
/-- An input cell that the front end may mention lies on the input cells. -/
lemma mem_frontInputs {R J K : ℕ} {z : Cell V I b} (h : FrontAllowed V I b R J K z)
    (hi : Input V I b z) : z ∈ frontInputs V I b J K := by
  simp only [frontInputs, mem_union]
  rcases z with (i | z)
  · cases i with
    | input i => exact Or.inl (Or.inl (mem_image_of_mem _ (mem_univ i)))
    | zero => exact hi.elim
    | tape t => exact hi.elim
    | found => exact hi.elim
    | result v => exact hi.elim
    | mask j v => exact hi.elim
    | out j v => exact hi.elim
    | wait j v => exact hi.elim
    | cur j v => exact hi.elim
    | both j v => exact hi.elim
    | bad j => exact hi.elim
    | seen j => exact hi.elim
    | hit j => exact hi.elim
    | go j => exact hi.elim
  · rcases z with j | j | _ | _ | _ | _ | _
    · exact Or.inl (Or.inr (mem_image_of_mem _ (mem_univ (⟨j, h⟩ : Fin J))))
    · exact Or.inr (mem_image_of_mem _ (mem_univ (⟨j, h⟩ : Fin K)))
    · exact hi.elim
    · exact hi.elim
    · exact hi.elim
    · exact hi.elim
    · exact hi.elim

/-- The success cell of the search is a cell of the front end. -/
lemma found_mem (o : Emit.Order V) (J K : ℕ) :
    (Sum.inl .found : Cell V I b) ∈ (frontCmd V I b o J K).cells := by
  simp [frontCmd, Cmd.cells]

/-- Outside its inputs, the front end mentions at most the cells of
`frontCells`. -/
lemma front_outside (o : Emit.Order V) (J K : ℕ) :
    ((frontCmd V I b o J K).cells \ frontInputs V I b J K).card ≤
      frontCells (Fintype.card V) (Fintype.card I) b := by
  have uses := front_uses V I b o J K
    (obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
      Meter.lowFee (Fintype.card V) (Fintype.card I) b + Emit.prep (Fintype.card V) (Fintype.card I) b)
    (by omega)
  refine (card_le_card fun z hz => ?_).trans (front_room V I b o J K)
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
  simp only [frontWork, mem_filter]
  exact ⟨(mem_cells_congr _ _ _ z).mp h1, fun hi => h2 (mem_frontInputs V I b (uses.cells z h1) hi)⟩

/-- The front end: at most `frontCode` nodes, loop bounds below `2 ^ n`, in a
room of `frontRoomBound` cells. -/
theorem laidOut_front (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    [DecidableEq I] (b : ℕ) (o : Emit.Order V) (J K : ℕ) :
    LaidOut (frontCmd V I b o J K)
      (frontRoomBound (Fintype.card V) (Fintype.card I) b J K)
      (frontCode (Fintype.card V) (Fintype.card I) b J K) (Fintype.card V) :=
  laidOut_room _ (frontInputs V I b J K) (inputBits (Fintype.card V) (Fintype.card I) b + J + K)
    (frontCells (Fintype.card V) (Fintype.card I) b) (frontCode (Fintype.card V) (Fintype.card I) b J K)
    (Fintype.card V) (card_frontInputs V I b J K) (front_outside V I b o J K) (front_code V I b o J K)
    (le_trans (front_top V I b o J K) (top_le_pow _))

end FrontRoom

/-! #### The midpoint evaluator -/

section EvalRoom
variable {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ}

/-- Outside the price table, the evaluator of depth `j` mentions at most
`wordCells`. -/
lemma eval_outside (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n j : ℕ) :
    ((evalCmd ov oq c n j : Cmd (WordCell V Q b)).cells \ evalInputs V Q b).card ≤
      wordCells ov.items.length oq.items.length b n j := by
  refine (card_le_card fun z hz => ?_).trans (eval_room ov oq c n j)
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
  simp only [mem_filter]
  exact ⟨(mem_cells_congr _ _ _ z).mp h1, fun x v y l e => by
    subst e; exact h2 (mem_image.mpr ⟨(x, v, y, l), mem_univ _, rfl⟩)⟩

/-- The midpoint evaluator: at most `evalCode` nodes, loop bounds below the
power of two of the larger of the states and one above the letters, in a room
of `evalRoomBound` cells. -/
theorem laidOut_eval {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ}
    (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n j : ℕ) :
    LaidOut (evalCmd ov oq c n j)
      (evalRoomBound ov.items.length oq.items.length b n j)
      (evalCode ov.items.length oq.items.length b n j)
      (evalWidth oq.items.length n) :=
  laidOut_room _ (evalInputs V Q b) (oq.items.length * ov.items.length * oq.items.length * (b + 2))
    (wordCells ov.items.length oq.items.length b n j)
    (evalCode ov.items.length oq.items.length b n j) (evalWidth oq.items.length n)
    (le_trans (card_evalInputs V Q b) (by rw [ov.count, oq.count]))
    (eval_outside ov oq c n j) (eval_size ov oq c n j)
    (le_trans (eval_top ov oq c n j) (eval_top_le _ _))

end EvalRoom

/-! #### The fallback -/

section FallRoom
variable {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ}

/-- Outside the prices, the fallback mentions at most `fallCells`. -/
lemma fall_outside (ov : Emit.Order V) (c : Arithmetic e) (n j : ℕ) (a : V) :
    ((fallCmd (b := b) ov c n j a : Cmd (FallCell V b e)).cells \ fallInputs V b e).card ≤
      fallCells (Fintype.card V) e n j := by
  refine (card_le_card fun z hz => ?_).trans (fall_room ov c n j a)
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
  simp only [mem_filter]
  exact ⟨(mem_cells_congr _ _ _ z).mp h1, fun u v i e => by
    subst e; exact h2 (mem_image.mpr ⟨(u, v, i), mem_univ _, rfl⟩)⟩

/-- The fallback: at most `fallCode` nodes, the loop bounds of the evaluator,
in a room of `fallRoomBound` cells. -/
theorem laidOut_fall {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : Emit.Order V)
    (c : Arithmetic e) (n j : ℕ) (a : V) :
    LaidOut (fallCmd (b := b) ov c n j a) (fallRoomBound (Fintype.card V) b e n j)
      (fallCode (Fintype.card V) e n j) (evalWidth ov.items.length n) :=
  laidOut_room _ (fallInputs V b e) (Fintype.card V * Fintype.card V * (b + 1))
    (fallCells (Fintype.card V) e n j) (fallCode (Fintype.card V) e n j) (evalWidth ov.items.length n)
    (card_fallInputs V b e) (fall_outside ov c n j a) (fall_code (b := b) ov c n j a)
    (le_trans (fall_top ov c n j a) (le_trans (eval_top ov ov c n j) (eval_top_le _ _)))

end FallRoom

/-! #### The recovery -/

section RecoverRoom
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b e : ℕ)

omit [Emit.Enum V] [Emit.Enum I] in
/-- An input cell that the front end may mention is an input cell of the
recovery. -/
lemma mem_recoverInputs {R J K : ℕ} {z : Cell V I b} (h : FrontAllowed V I b R J K z)
    (hi : Input V I b z) : Sum.inl z ∈ recoverInputs V I b e J K :=
  mem_image_of_mem _ (mem_frontInputs V I b h hi)

omit [Emit.Enum V] [Emit.Enum I] in
/-- A price cell of the fallback is a data cell of the recovery. -/
lemma price_recoverInput (u v : V) (i : Fin (b + 1)) (J K : ℕ) :
    fallAt (I := I) (FallCell.price u v i) ∈ recoverInputs V I b e J K :=
  mem_image_of_mem _ (mem_frontInputs V I b (R := 0) trivial trivial)

/-- Outside its inputs, the recovery mentions at most the cells of the front
end, of the fallback and of the selection, and the kits within their room. -/
lemma recover_outside (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) {Ω : Finset (RunCell V I b e)} {W : ℕ}
    (hΩ : ∀ t, (opt t).cells ⊆ Ω) (hW : Ω.card ≤ W) :
    ((recoverCmd o J K c j opt).cells \ recoverInputs V I b e J K).card ≤
      frontCells (Fintype.card V) (Fintype.card I) b + fallCells (Fintype.card V) e (Fintype.card V) j +
        selCells (Fintype.card V) e + Fintype.card V * W := by
  have uses := front_uses V I b o J K
    (obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
      Meter.lowFee (Fintype.card V) (Fintype.card I) b + Emit.prep (Fintype.card V) (Fintype.card I) b)
    (by omega)
  have cont := continue_uses o c j opt
  -- the sizes of the parts: the cells of the front end, of the fallback and of the selection,
  -- and the room of the kits when there is a kit to run
  have hA : Finset.card (Finset.image (Sum.inl : Cell V I b → RunCell V I b e)
      (frontWork V I b (frontCmd V I b o J K))) ≤
      frontCells (Fintype.card V) (Fintype.card I) b :=
    card_image_le.trans (front_room V I b o J K)
  have hB : Finset.card (Finset.image (fallAt (V := V) (I := I) (b := b) (e := e))
      (fallList (b := b) (e := e) o (Fintype.card V) j (scalarGates e)).toFinset) ≤
      fallCells (Fintype.card V) e (Fintype.card V) j :=
    card_image_le.trans ((List.toFinset_card_le _).trans (length_fallList o (Fintype.card V) j).le)
  have hC : Finset.card (selection (V := V) I b e) ≤ selCells (Fintype.card V) e :=
    card_selection
  have hΩ' : (Ω.filter fun _ => 0 < Fintype.card V).card ≤ Fintype.card V * W := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · simp [h]
    · exact le_trans (card_filter_le _ _) (le_trans hW (Nat.le_mul_of_pos_left W h))
  -- the cells outside the inputs lie in the union of the parts
  refine le_trans (b := Finset.card (Finset.image (Sum.inl : Cell V I b → RunCell V I b e)
      (frontWork V I b (frontCmd V I b o J K)) ∪
    (Finset.image (fallAt (V := V) (I := I) (b := b) (e := e))
      (fallList (b := b) (e := e) o (Fintype.card V) j (scalarGates e)).toFinset ∪
    (selection (V := V) I b e ∪ Ω.filter fun _ => 0 < Fintype.card V)))) (card_le_card ?_) ?_
  · intro z hz
    obtain ⟨h1, ni⟩ := mem_sdiff.mp hz
    simp only [recoverCmd, Cmd.cells, cells_rename, mem_union, mem_insert, mem_image] at h1
    rcases h1 with ⟨y, hy, e⟩ | rfl | hz | hz
    · subst e
      refine mem_union_left _ (mem_image_of_mem (Sum.inl : Cell V I b → RunCell V I b e) ?_)
      simp only [frontWork, mem_filter]
      exact ⟨(mem_cells_congr _ _ _ y).mp hy,
        fun hi => ni (mem_recoverInputs V I b e (uses.cells y hy) hi)⟩
    · refine mem_union_left _ (mem_image_of_mem (Sum.inl : Cell V I b → RunCell V I b e) ?_)
      simp only [frontWork, mem_filter]
      exact ⟨(mem_cells_congr _ _ _ _).mp (found_mem V I b o J K), fun hi => hi.elim⟩
    · rcases cont.cells z hz with h | hk | ⟨x, hx, e⟩
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ h))
      · obtain ⟨t, ht, hy⟩ := (mem_biUnion_inst _ _ _ z).mp hk
        exact mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨hΩ t ((mem_cells_congr _ _ _ _).mp hy),
            Nat.lt_of_le_of_lt (Nat.zero_le t) (mem_range.mp ht)⟩)))
      · subst e
        refine mem_union_right _ (mem_union_left _ (mem_image_of_mem
          (fallAt (V := V) (I := I) (b := b) (e := e)) ?_))
        refine List.mem_toFinset.mpr (mem_fallList o (Fintype.card V) hx fun u v i hxe => ni
          (by subst hxe; exact price_recoverInput V I b e u v i J K))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _
        ((uses_clearScalar (Q := (· ∈ selection (V := V) I b e)) fun l => by
          simp [selection]).cells z hz)))
  · refine le_trans (b := frontCells (Fintype.card V) (Fintype.card I) b +
        (fallCells (Fintype.card V) e (Fintype.card V) j +
          (selCells (Fintype.card V) e + Fintype.card V * W))) ?_ (by omega)
    refine le_trans (card_union_le _ _) ?_
    refine Nat.add_le_add hA ?_
    refine le_trans (card_union_le _ _) ?_
    refine Nat.add_le_add hB ?_
    refine le_trans (card_union_le _ _) ?_
    exact Nat.add_le_add hC hΩ'

/-- The recovery: at most `recoverCode` nodes, the loop bounds of the labels,
the evaluator and the kits, in a room of `recoverRoomBound` cells: the
inputs, the cells of the front end, of the fallback and of the selection, and
the kits within their room. -/
theorem laidOut_recover (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    [DecidableEq I] (b e : ℕ) (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) {C v W : ℕ} (Ω : Finset (RunCell V I b e)) (hC : ∀ t, (opt t).size ≤ C)
    (hT : ∀ t, (opt t).top ≤ 2 ^ v) (hΩ : ∀ t, (opt t).cells ⊆ Ω) (hW : Ω.card ≤ W) :
    LaidOut (recoverCmd o J K c j opt)
      (recoverRoomBound (Fintype.card V) (Fintype.card I) b J K e j W)
      (recoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
      (recoverWidth (Fintype.card V) o.items.length v) := by
  have h1 : Fintype.card V + 1 ≤ 2 ^ recoverWidth (Fintype.card V) o.items.length v := by
    refine le_trans (top_le_pow _) (Nat.pow_le_pow_right (by omega) ?_)
    simp only [recoverWidth]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : evalTop o.items.length (Fintype.card V) ≤
      2 ^ recoverWidth (Fintype.card V) o.items.length v := by
    refine le_trans (eval_top_le _ _) (Nat.pow_le_pow_right (by omega) ?_)
    simp only [recoverWidth, evalWidth]
    exact le_max_left _ _
  have h3 : 2 ^ v ≤ 2 ^ recoverWidth (Fintype.card V) o.items.length v := by
    refine Nat.pow_le_pow_right (by omega) ?_
    simp only [recoverWidth]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine laidOut_room _ (recoverInputs V I b e J K)
    (inputBits (Fintype.card V) (Fintype.card I) b + J + K)
    (frontCells (Fintype.card V) (Fintype.card I) b + fallCells (Fintype.card V) e (Fintype.card V) j +
      selCells (Fintype.card V) e + Fintype.card V * W)
    (recoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
    (recoverWidth (Fintype.card V) o.items.length v) (card_recoverInputs V I b e J K)
    (recover_outside V I b e o J K c j opt hΩ hW) (recover_code o J K c j hC) ?_
  refine le_trans (recover_top V I b e o J K c j opt (fun t => le_trans (hT t) h3)
    (fun a => le_trans (fall_top o c (Fintype.card V) j a) (le_trans (eval_top o o c (Fintype.card V) j) h2))) ?_
  exact max_le h1 (max_le le_rfl le_rfl)

end RecoverRoom

/-! #### The guess search -/

section GuessRoom
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b a : ℕ)

open scoped Circuit.GuessSlot in
/-- Outside its inputs, the guess search mentions at most `guessCells`. -/
lemma guess_outside (o : Emit.Order V) (m : ℕ) :
    ((guessSearchCmd V I b a o m).cells \ guessInputs V I b a).card ≤
      guessCells (Fintype.card V) (guessGates (Fintype.card V) a b) (min m (Fintype.card V)) a := by
  refine (card_le_card fun z hz => ?_).trans (guessSearchCmd_room o m)
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
  simp only [gWork, mem_filter]
  exact ⟨(mem_cells_congr _ _ _ z).mp h1, fun i e => by
    subst e; exact h2 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩

open scoped Circuit.GuessSlot in
/-- The guess search: at most `guessCmdCode` nodes, loop bounds below the power
of two of one above the square of the label count, in a room of
`guessRoomBound` cells. -/
theorem laidOut_guessSearch (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : Emit.Order V) (m : ℕ) :
    LaidOut (guessSearchCmd V I b a o m)
      (guessRoomBound (Fintype.card V) (Fintype.card I) a b (guessGates (Fintype.card V) a b) (min m (Fintype.card V)))
      (guessCmdCode (Fintype.card V) (guessGates (Fintype.card V) a b) a)
      (Fintype.card V * Fintype.card V + 1) := by
  have h1 := guess_top_bound (Fintype.card V)
  have h2 := top_le_pow (Fintype.card V * Fintype.card V + 1)
  refine laidOut_room _ (guessInputs V I b a)
    (inputBits (Fintype.card V) (Fintype.card I) b +
      (2 * Fintype.card V + a * (Fintype.card V * Fintype.card V + 1)))
    (guessCells (Fintype.card V) (guessGates (Fintype.card V) a b) (min m (Fintype.card V)) a)
    (guessCmdCode (Fintype.card V) (guessGates (Fintype.card V) a b) a)
    (Fintype.card V * Fintype.card V + 1) (card_guessInputs V I b a) (guess_outside V I b a o m)
    (guessSearchCmd_size o m) ?_
  refine le_trans (guessSearchCmd_top V I b a o m) ?_
  omega

end GuessRoom

/-! #### The enumeration of small targets -/

section SmallRoom
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b k a : ℕ)

/-- Outside its inputs, the enumeration mentions at most `smallCells`. -/
lemma small_outside :
    ((smallSearchCmd V I b k a).cells \ smallInputs V I b k a).card ≤
      smallCells (Fintype.card V) k a b := by
  refine (card_le_card fun z hz => ?_).trans smallSearchCmd_room
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
  simp only [smallWork, mem_filter]
  exact ⟨(mem_cells_congr _ _ _ z).mp h1, fun i e => by
    subst e; exact h2 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩

/-- The enumeration of small targets: at most `smallCode` nodes, loop bounds
below the power of two of the larger of the label count and the type count, in
a room of `smallRoomBound` cells. -/
theorem laidOut_smallSearch (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
    LaidOut (smallSearchCmd V I b k a) (smallRoomBound (Fintype.card V) (Fintype.card I) k a b)
      (smallCode (Fintype.card V) k a b) (max (Fintype.card V) a) :=
  laidOut_room _ (smallInputs V I b k a)
    (inputBits (Fintype.card V) (Fintype.card I) b + (k * Fintype.card V + k * a))
    (smallCells (Fintype.card V) k a b) (smallCode (Fintype.card V) k a b) (max (Fintype.card V) a)
    (card_smallInputs V I b k a) (small_outside V I b k a) smallSearchCmd_size
    (le_trans (smallSearchCmd_top V I b k a) (top_le_pow _))

end SmallRoom

end Laid

end ATSPCore.Build
