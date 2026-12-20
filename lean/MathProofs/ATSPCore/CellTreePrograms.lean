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
width of its dimensions, and is constructed from the blueprint of its nodes
within the time of that bound, its cell count and that width (`LaidOut`); so
the written image determines it. The commands without loops are recognised by
`Cmd.Flat`, and the loop bounds of the seven commands are bounded by
`Cmd.top`. The equality decisions of the cell types are named once, so that
the cells of a command are the same finite set in its size bound and in its
construction. -/
namespace ATSPCore.Build
open Circuit ATSPCore.Meter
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
open Circuit ATSPCore.Cells ATSPCore.Meter
open scoped Classical

variable {A : Type} [DecidableEq A]

/-- A command is laid out within the node bound `K` and the width `v` when it
has at most `K` nodes, loop bounds below `2 ^ v`, and is constructed there from
its blueprint; by `tree_constructed_unique` the written image then determines
it among the commands of at most `K` nodes, loop bounds below `2 ^ v` and
cells among its own. -/
def LaidOut (p : Cmd A) (K v : ℕ) : Prop := p.size ≤ K ∧ p.top ≤ 2 ^ v ∧ TreeConstructed p K v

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


/-! ### The seven commands are laid out -/

section Laid

/-- The recognition search: at most `searchCode` nodes, loop bounds below
`2 ^ n`, constructed within the time of `searchCode`, its cells and `n`. -/
theorem laidOut_search {X V : Type} [Fintype V] [DecidableEq V] {c : Net (X ⊕ V) V} [DecidableEq X]
    {d g : ℕ} (o : Emit.Order V) (hg : c.ops.length ≤ g) :
    LaidOut (searchCmd o c d) (searchCode (Fintype.card V) g d) (Fintype.card V) :=
  ⟨search_size o hg d, le_trans (search_top o d) (top_le_pow _), tree_constructed_of_size _ _ _⟩

/-- The front end: at most `frontCode` nodes, loop bounds below `2 ^ n`. -/
theorem laidOut_front (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    [DecidableEq I] (b : ℕ) (o : Emit.Order V) (J K : ℕ) :
    LaidOut (frontCmd V I b o J K) (frontCode (Fintype.card V) (Fintype.card I) b J K) (Fintype.card V) :=
  ⟨front_code V I b o J K, le_trans (front_top V I b o J K) (top_le_pow _), tree_constructed_of_size _ _ _⟩

/-- The midpoint evaluator: at most `evalCode` nodes, loop bounds below the
power of two of the larger of the states and one above the letters. -/
theorem laidOut_eval {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ}
    (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n j : ℕ) :
    LaidOut (evalCmd ov oq c n j) (evalCode ov.items.length oq.items.length b n j)
      (evalWidth oq.items.length n) :=
  ⟨eval_size ov oq c n j, le_trans (eval_top ov oq c n j) (eval_top_le _ _), tree_constructed_of_size _ _ _⟩

/-- The fallback: at most `fallCode` nodes, the loop bounds of the evaluator. -/
theorem laidOut_fall {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : Emit.Order V)
    (c : Arithmetic e) (n j : ℕ) (a : V) :
    LaidOut (fallCmd (b := b) ov c n j a) (fallCode (Fintype.card V) e n j) (evalWidth ov.items.length n) :=
  ⟨fall_code (b := b) ov c n j a,
    le_trans (fall_top ov c n j a) (le_trans (eval_top ov ov c n j) (eval_top_le _ _)),
    tree_constructed_of_size _ _ _⟩

/-- The recovery: at most `recoverCode` nodes, the loop bounds of the labels,
the evaluator and the kits. -/
theorem laidOut_recover (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    [DecidableEq I] (b e : ℕ) (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) {C v : ℕ} (hC : ∀ t, (opt t).size ≤ C)
    (hT : ∀ t, (opt t).top ≤ 2 ^ v) :
    LaidOut (recoverCmd o J K c j opt) (recoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
      (recoverWidth (Fintype.card V) o.items.length v) := by
  refine ⟨recover_code o J K c j hC, ?_, tree_constructed_of_size _ _ _⟩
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
  refine le_trans (recover_top V I b e o J K c j opt (fun t => le_trans (hT t) h3)
    (fun a => le_trans (fall_top o c (Fintype.card V) j a) (le_trans (eval_top o o c (Fintype.card V) j) h2))) ?_
  exact max_le h1 (max_le le_rfl le_rfl)

/-- The guess search: at most `guessCmdCode` nodes, loop bounds below the power
of two of one above the square of the label count. -/
theorem laidOut_guessSearch (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : Emit.Order V) (m : ℕ) :
    LaidOut (guessSearchCmd V I b a o m)
      (guessCmdCode (Fintype.card V) (guessGates (Fintype.card V) a b) a)
      (Fintype.card V * Fintype.card V + 1) := by
  refine ⟨guessSearchCmd_size o m, ?_, tree_constructed_of_size _ _ _⟩
  have h1 := guess_top_bound (Fintype.card V)
  have h2 := top_le_pow (Fintype.card V * Fintype.card V + 1)
  refine le_trans (guessSearchCmd_top V I b a o m) ?_
  omega

/-- The enumeration of small targets: at most `smallCode` nodes, loop bounds
below the power of two of the larger of the label count and the type count. -/
theorem laidOut_smallSearch (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
    LaidOut (smallSearchCmd V I b k a) (smallCode (Fintype.card V) k a b) (max (Fintype.card V) a) :=
  ⟨smallSearchCmd_size, le_trans (smallSearchCmd_top V I b k a) (top_le_pow _),
    tree_constructed_of_size _ _ _⟩

/-- The time of a laid-out command: at most the fifth power of the largest of
its cell count, its node bound and its width, plus two. -/
theorem LaidOut.time {p : Cmd A} {K v : ℕ} (h : LaidOut p K v)
    (s : Store (TRoom K (Nat.clog 2 (p.cells.card + 1)) v p.cells.card))
    (hs : ∀ x, s (.inl x) = treeBlueprint K _ v (cellIndex p.cells) p x) :
    ∃ s' t, Runs (treeEmitter K _ v p.cells.card (fun e => cellIndex p.cells (lineCell p.cells e))) s s' t ∧
      t ≤ (max p.cells.card (max K (v + 1)) + 2) ^ 5 ∧
      (∀ y, s' (.inr y) = treeImage K v (lineCell p.cells) p y) ∧
      ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z :=
  h.2.2.fifth s hs

end Laid

end ATSPCore.Build
