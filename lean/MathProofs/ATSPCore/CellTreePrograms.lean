import MathProofs.ATSPCore.CellTree
import MathProofs.ATSPCore.CellSearch
import MathProofs.ATSPCore.CellFront
import MathProofs.ATSPCore.CellWordEval
import MathProofs.ATSPCore.CellFallback
import MathProofs.ATSPCore.CellDispatch
import MathProofs.ATSPCore.TypedGuessSearch
import MathProofs.ATSPCore.TypedSmallSearch

/-! Construction bounds for the cell commands. Each of the seven cell
commands has at most as many nodes as its proved code bound and is
constructed from the blueprint of its nodes within the time of that bound,
its cell count and the width of its loop bounds. The equality decisions of
the cell types are named once, so that the cells of a command are the same
finite set in its size bound and in its construction. -/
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


/-- A command is laid out within the node bound `K` and the width `v` when it
has at most `K` nodes and is constructed there from its blueprint. -/
def LaidOut (p : Cmd A) (K v : ℕ) : Prop := p.size ≤ K ∧ TreeConstructed p K v

/-- The node bound of the recognition search: one level per depth, the search
in a level, and the shared cells. -/
def searchCode (n g d : ℕ) : ℕ := (d + 1) * (2 * g + 24 * n + 43) + 2 * n + 4

/-- The node bound of the midpoint evaluator at depth `j`: `2 ^ j` times the
size of a depth. -/
def evalCode (Nv Nq b n j : ℕ) : ℕ :=
  2 ^ j * (leafSize Nv Nq b + nodeSize Nv Nq b n)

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

/-- The recognition search is laid out within its node bound. -/
theorem laidOut_search (hg : c.ops.length ≤ g) (v : ℕ) :
    LaidOut (searchCmd o c d) (searchCode (Fintype.card V) g d) v :=
  ⟨search_size o hg d, tree_constructed_of_size _ _ _⟩

end Search

section Front
variable (V I : Type) [Fintype V] [Fintype I] (b : ℕ)

/-- The front end is laid out within its node bound. -/
theorem laidOut_front [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (o : Emit.Order V) (J K v : ℕ) :
    LaidOut (frontCmd V I b o J K) (frontCode (Fintype.card V) (Fintype.card I) b J K) v :=
  ⟨front_code V I b o J K, tree_constructed_of_size _ _ _⟩

end Front

section Eval
variable {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] (ov : Emit.Order V)
  (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)

omit [DecidableEq V] [DecidableEq Q] in
/-- The midpoint evaluator keeps its node bound. -/
lemma eval_size (j : ℕ) :
    (evalCmd ov oq c n j).size ≤ evalCode ov.items.length oq.items.length b n j := by
  have h := size_eval ov oq c n j
  unfold evalCode
  omega

/-- The midpoint evaluator is laid out within its node bound. -/
theorem laidOut_eval (j v : ℕ) :
    LaidOut (evalCmd ov oq c n j) (evalCode ov.items.length oq.items.length b n j) v :=
  ⟨eval_size ov oq c n j, tree_constructed_of_size _ _ _⟩

end Eval

section Fall
variable {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : Emit.Order V) (c : Arithmetic e) (n : ℕ)

/-- The fallback is laid out within its node bound. -/
theorem laidOut_fall (j v : ℕ) (a : V) :
    LaidOut (fallCmd (b := b) ov c n j a) (fallCode (Fintype.card V) e n j) v :=
  ⟨fall_code (b := b) ov c n j a, tree_constructed_of_size _ _ _⟩

end Fall

section Recover
variable (V I : Type) [Fintype V] [Fintype I] (b e : ℕ)

/-- The recovery is laid out within its node bound. -/
theorem laidOut_recover [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (o : Emit.Order V) (J K v : ℕ) (c : Arithmetic e) (j : ℕ)
    {opt : ℕ → Cmd (RunCell V I b e)} {C : ℕ} (hC : ∀ t, (opt t).size ≤ C) :
    LaidOut (recoverCmd o J K c j opt)
      (recoverCode (Fintype.card V) (Fintype.card I) b J K e j C) v :=
  ⟨recover_code o J K c j hC, tree_constructed_of_size _ _ _⟩

end Recover

section Guess
variable (V I : Type) [Fintype V] [Fintype I] (b a : ℕ)

/-- The guess search is laid out within its node bound. -/
theorem laidOut_guessSearch [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
    (o : Emit.Order V) (m v : ℕ) :
    LaidOut (guessSearchCmd V I b a o m)
      (guessCmdCode (Fintype.card V) (guessGates (Fintype.card V) a b) a) v :=
  ⟨guessSearchCmd_size o m, tree_constructed_of_size _ _ _⟩

end Guess

section Small
variable (V I : Type) [Fintype V] [Fintype I] (b k a : ℕ)

/-- The enumeration of small targets is laid out within its node bound. -/
theorem laidOut_smallSearch [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] (v : ℕ) :
    LaidOut (smallSearchCmd V I b k a) (smallCode (Fintype.card V) k a b) v :=
  ⟨smallSearchCmd_size, tree_constructed_of_size _ _ _⟩

end Small

end ATSPCore.Build
