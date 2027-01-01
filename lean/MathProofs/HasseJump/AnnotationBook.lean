import MathProofs.HasseJump.AnnotationCopies

/-! # Palette data for a single numerical interpreter

Only the finite transition system goes into the book. Addresses need
not agree with a particular enumeration chosen by the logic. The book
knows neither the named expression nor the order of the colour list.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open Binary (Word)
attribute [local instance] rawFintype

abbrev Cube := List (List (List ℕ))
abbrev Book := ((List ℕ × List ℕ) × ℕ × Word) ×
  (Cube × List (List Word)) × (Cube × Cube) × List Cube

def triple (t : Cube) (i j a : ℕ) := ((t.getD i []).getD j []).getD a 0

def flag (b : Book) (i : ℕ) (x : Bool × Bool) :=
  triple b.2.1.1 i x.1.toNat x.2.toNat

def bit (b : Book) (p i j : ℕ) := ((b.2.1.2.getD p []).getD i []).getD j false

def unite (b : Book) (s t p q : ℕ) := triple (b.2.2.2.getD s []) t p q

structure Labels (k : ℕ) where
  rid : Report (Fin k) → ℕ
  pid : Panel (Fin k) → ℕ
  inj : Function.Injective rid
  distinct : Function.Injective pid

variable {k : ℕ}

structure Describes (l : Labels k) (b : Book) : Prop where
  reports : Copies l.rid Finset.univ.toList b.1.1.1
  panels : Copies l.pid Finset.univ.toList b.1.1.2
  empty : b.1.2.1 = l.rid (blank (Fin k))
  finalBit : ∀ s, b.1.2.2.getD (l.rid s) false = pass s
  leafBit : ∀ i : Fin k, ∀ x, flag b i.val x = l.rid (atom (i,x))
  cell : ∀ p, ∀ i j : Fin k, bit b (l.pid p) i.val j.val = p i j
  paint : ∀ i j : Fin k, ∀ s, triple b.2.2.1.1 i.val j.val (l.rid s) =
    l.rid (step (Term.recode i j) (fun _ _ => false) s)
  link : ∀ i j : Fin k, ∀ s, triple b.2.2.1.2 i.val j.val (l.rid s) =
    l.rid (step id (fun u v => decide (u = i ∧ v = j)) s)
  fork : ∀ s t p q, unite b (l.rid s) (l.rid t) (l.pid p) (l.pid q) =
    l.rid (combine p q s t)

def Good (k : ℕ) (b : Book) := ∃ l : Labels k, Describes l b

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
