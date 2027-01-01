import MathProofs.HasseJump.CountMask

/-! # Specializing a program without renumbering cells

A prefix can delete products within a line. Even when all its products
go away, the line stays in the program. In particular both names for
every row are independent of the prefix.
-/

namespace HasseJump.CountProgram.Guarded
open Builder
open Binary (Word)

abbrev Factor := Mask × ℕ × ℕ
abbrev RowLine := List Factor
abbrev Program := List RowLine
abbrev Block (α : Type) := Program × (α → Names)

def keep (bits : Word) (e : Factor) : Line := bif allows bits e.1 then [e.2] else []

def resolve (bits : Word) (l : RowLine) : Line := l.flatMap (keep bits)

def strip (bits : Word) (p : Program) : Plan := p.map (resolve bits)

def mark (m : Mask) (l : Line) : RowLine := l.map fun e => (m,e)

theorem resolve_mark (bits : Word) (m : Mask) (l : Line) :
    resolve bits (mark m l) = (bif allows bits m then l else []) := by
  induction l with
  | nil => cases allows bits m <;> rfl
  | cons e es ih =>
    change resolve bits ((m,e) :: mark m es) = _
    rw [resolve,List.flatMap_cons]
    unfold resolve at ih
    rw [ih]
    cases h : allows bits m <;> simp [keep,h]

theorem resolve_flat {α : Type} (bits : Word) (xs : List α) (f : α → RowLine)
    (g : α → Line) (ok : ∀ x, resolve bits (f x) = g x) :
    resolve bits (xs.flatMap f) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold resolve at ok ih ⊢
    rw [List.flatMap_cons,List.flatMap_append,ok x,ih,List.flatMap_cons]

/-- Translate both absolute names while retaining the mask. -/
def shift (n : ℕ) (l : RowLine) : RowLine :=
  l.map fun e => (e.1,n+1-e.2.1,n+1-e.2.2)

theorem resolve_shift (bits : Word) (p : Program) (l : RowLine) :
    resolve bits (shift p.length l) = relative (strip bits p) (resolve bits l) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    change resolve bits ((e.1,p.length+1-e.2.1,p.length+1-e.2.2) :: shift p.length es) = _
    simp only [resolve,List.flatMap_cons,relative,List.map_append] at ih ⊢
    rw [ih]
    cases h : allows bits e.1 <;> simp [keep,h,addr,strip]

def storePair (p : Program) (l : RowLine) : Program :=
  let a := p ++ [shift p.length l]
  a ++ [shift a.length (mark [] [(0,p.length+2)])]

theorem strip_store (bits : Word) (p : Program) (l : RowLine) :
    strip bits (storePair p l) = save (strip bits p) (resolve bits l) := by
  have append (q : Program) (r : RowLine) :
      strip bits (q ++ [shift q.length r]) = write (strip bits q) (resolve bits r) := by
    change (q ++ [shift q.length r]).map (resolve bits) =
      q.map (resolve bits) ++ [relative (strip bits q) (resolve bits r)]
    rw [List.map_append,List.map_cons,List.map_nil,resolve_shift]
  dsimp only [storePair]
  rw [append,append,resolve_mark,allows_empty]
  simp only [save,strip,List.length_map,Bool.cond_true]

variable {α : Type} [DecidableEq α]

def emit (p : Program) (f : α → RowLine) : List α → Block α
  | [] => (p,fun _ => (1,0))
  | u :: us =>
    let b := emit p f us
    (storePair b.1 (f u),fun v => if v = u then (b.1.length+2,b.1.length+3) else b.2 v)

def readBlock (bits : Word) (b : Block α) : Batch α := (strip bits b.1,b.2)

theorem read_emit (bits : Word) (p : Program) (f : α → RowLine) (g : α → Line)
    (xs : List α) (ok : ∀ x, resolve bits (f x) = g x) :
    readBlock bits (emit p f xs) = batch (strip bits p) g xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [emit,batch,← ih,readBlock,strip_store,ok,names]
    simp only [strip,List.length_map]

end HasseJump.CountProgram.Guarded
