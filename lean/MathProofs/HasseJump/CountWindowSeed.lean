import MathProofs.HasseJump.CountTargetOrder
import MathProofs.HasseJump.CountWindow

/-! # Executable initial terms for the full score window

The comparison code need not be a dense ranking. Use its entries as
labels and count their distinct values. The proof compresses them to
the unique candidate order, including for rows with impossible bits.
-/

namespace HasseJump.CountProgram.Window
open Builder Guarded Sheets SignedBags
variable {V : Type} [DecidableEq V] [Fintype V] (w : Weight V)

def labels (b : List V) (r : Row) : V → ℕ := fun x => r.1.g.getD (b.idxOf x) 0

def start {α : Type} (b : List V) (E : Arcs V) (r : Row)
    (k : Arcs V → Row → ℤ → List α) : List α :=
  let f := labels b r
  let T := tied E f
  letI : Decidable (Legal (fun _ _ => True) E f) := by
    unfold Legal Checks OutOk InOk
    infer_instance
  if Legal (fun _ _ => True) E f then
    k T (stateOf T b f,SignedDecisions.score w T)
      (polarity (b.toFinset.image f).card * polarity (cardRel T))
  else []

def leaf (keys : List (V × V)) (b : List V) (E : Arcs V) (r : Row) : RowLine :=
  start w b E r fun T u d =>
    Guarded.mark (mask keys fun e bit => decide (E e.1 e.2 = true → T e.1 e.2 = bit))
      (selectTerm (1,0) (1,0) r u d)

def joinTerms (b c e : List V) (xs ys : List Row) (i j : Row → Names) (r : Row) : Line :=
  start w b noArcs r fun _ =>
    visit b c xs fun x => visit b e ys fun y => selectTerm (i x) (j y) r

open scoped Classical

private theorem start_eq {α : Type} (b : List V) (E : Arcs V) (r : Row)
    (sub : endsOf E ⊆ b.toFinset) (k : Arcs V → Row → ℤ → List α) :
    start w b E r k =
      let a := readOrder b r
      let f := rank a
      let T := tied E f
      if Legal (fun _ _ => True) E f then
        k T (stateOf T b f,SignedDecisions.score w T) (charge a * polarity (cardRel T))
      else [] := by
  let f := labels b r
  let a := readOrder b r
  have same : Same b.toFinset f (rank a) := compressed b.toFinset f
  have sign : polarity (b.toFinset.image f).card = charge a :=
    congrArg polarity (Sheets.levels b.toFinset f).symm
  have state (T : Arcs V) : stateOf T b f = stateOf T b (rank a) := by
    simp only [stateOf,same.code (l := b) (Finset.Subset.refl b.toFinset)]
  dsimp only [start]
  refine ite_congr (propext (legal_local sub same (fun _ _ => True))) (fun _ => ?_) (fun _ => rfl)
  rw [tied_local sub same,state,sign]

theorem leaf_eq (keys : List (V × V)) (b : List V) (E : Arcs V) (nd : b.Nodup)
    (sub : endsOf E ⊆ b.toFinset) :
    leaf w keys b E = Guarded.tip keys w b E := by
  funext r
  rw [leaf,start_eq w b E r sub,tip_single b r w nd]
  rfl

theorem joinTerms_eq (b c e : List V) (xs ys : List Row) (i j : Row → Names) (nd : b.Nodup) :
    joinTerms w b c e xs ys i j =
      forkLine (fun _ _ => True) w b c e xs ys i j := by
  have sub : endsOf (noArcs : Arcs V) ⊆ b.toFinset := by
    intro x hx
    simp [mem_endsOf,noArcs] at hx
  funext r
  rw [joinTerms,start_eq w b noArcs r sub,fork_single b r w nd]
  rfl

end HasseJump.CountProgram.Window
