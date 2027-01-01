import MathProofs.DyadicRank.SlabWindow

/-! The online store has one extra bit per word. Only this bit
is read in a vacancy search. Unused payload may be stale. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Arena (Word)
open Slab (Bank Window load)
variable {w i j : ℕ} {a b : Bank}

structure Store (w : ℕ) where
  count : ℕ
  bits : Bank

def start (w i : ℕ) := i*(w+1)

theorem separated (w : ℕ) (h : i < j) : start w i + 1 + w ≤ start w j := by
  rw [start,start,add_assoc,add_comm 1 w,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

def Store.Fits (s : Store w) := s.bits.size = start w s.count

def empty (w : ℕ) : Store w := ⟨0,#[]⟩

theorem empty_fits (w : ℕ) : (empty w).Fits := by simp [Store.Fits,empty,start]

def flag (w : ℕ) (a : Bank) (i : ℕ) := (load 1 (start w i) a).val

def view (w : ℕ) (a : Bank) (i : ℕ) : Option (Word w) :=
  if flag w a i = 1 then some (load w (start w i + 1) a) else none

def Store.read (s : Store w) (i : ℕ) := if i < s.count then view w s.bits i else none

theorem read_live (s : Store w) (i : ℕ) :
    s.read i ≠ none ↔ i < s.count ∧ flag w s.bits i = 1 := by
  by_cases hi : i < s.count <;> by_cases hf : flag w s.bits i = 1 <;>
    simp [Store.read,view,hi,hf]

theorem view_eq (hl : load 1 (start w j) b = load 1 (start w j) a)
    (hr : load w (start w j+1) b = load w (start w j+1) a) :
    view w b j = view w a j := by
  have he : flag w b j = flag w a j := congrArg Fin.val hl
  unfold view
  rw [he,hr]

theorem view_away (h : Window (start w i) (start w i+1+w) a b) (hne : j ≠ i) :
    view w b j = view w a j := by
  have hd : start w j+1+w ≤ start w i ∨ start w i+1+w ≤ start w j :=
    (lt_or_gt_of_ne hne).imp (separated w) (separated w)
  have hl : load 1 (start w j) b = load 1 (start w j) a := h.read (by omega)
  have hr : load w (start w j+1) b = load w (start w j+1) a := h.read (by omega)
  exact view_eq hl hr

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
