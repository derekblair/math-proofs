import MathProofs.DyadicRank.PrimeImage

/-! Encode fixed-length arrays by concatenating equally wide cells.
The low field is cell zero. Decoding is required only on the image
of the encoder. No field is reserved for a length. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word narrow)
open Radix.PrimeTape (concatWord splitWord split_concat)
variable {α : Type} {b k : ℕ}

structure CellCode (α : Type) (b : ℕ) where
  write : α → Word b
  read : Word b → Option α
  law : ∀ x, read (write x) = some x

def joinCells (b : ℕ) : (k : ℕ) → List (Word b) → Word (b*k)
  | 0, _ => narrow _ 0
  | _+1, [] => narrow _ 0
  | k+1, x :: xs => concatWord (joinCells b k xs) x

def splitCells (b : ℕ) : (k : ℕ) → Word (b*k) → List (Word b)
  | 0, _ => []
  | k+1, z =>
    let p := splitWord (b*k) b z
    p.2 :: splitCells b k p.1

theorem split_joinCells (xs : List (Word b)) (h : xs.length = k) :
    splitCells b k (joinCells b k xs) = xs := by
  subst k
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,joinCells,splitCells,split_concat,ih]

def CellCode.pack (c : CellCode α b) (k : ℕ) (a : Array α) :=
  joinCells b k (a.toList.map c.write)

def CellCode.unpack (c : CellCode α b) (k : ℕ) (z : Word (b*k)) :=
  ((splitCells b k z).filterMap c.read).toArray

private theorem read_cells (c : CellCode α b) (xs : List α) :
    (xs.map c.write).filterMap c.read = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.filterMap_cons,c.law,ih]

theorem CellCode.roundtrip (c : CellCode α b) (a : Array α) (h : a.size = k) :
    c.unpack k (c.pack k a) = a := by
  have he : (a.toList.map c.write).length = k := by simpa using h
  have ht : a.toList.toArray = a := by simp
  rw [CellCode.unpack,CellCode.pack,split_joinCells _ he,read_cells,ht]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
