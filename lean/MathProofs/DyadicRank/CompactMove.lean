import MathProofs.DyadicRank.SlabWindow

/-! Bitwise relocation within one fixed array. The source and destination
intervals may overlap. A move preserves all bits outside the destination. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Slab (Bank Window load)
open Arena (narrow)
open Radix.PrimeTape (concatWord)
variable {s d n : ℕ} {a b : Bank}

structure Moved (s d n : ℕ) (a b : Bank) : Prop where
  frame : Window d (d+n) a b
  bits : ∀ j < n, b[d+j]? = a[s+j]?

theorem Moved.read (h : Moved s d n a b) (w i : ℕ) (hi : i+w ≤ n) :
    load w (d+i) b = load w (s+i) a := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    change concatWord (load w (d+i+1) b) (b[d+i]?.getD (narrow 1 0)) =
      concatWord (load w (s+i+1) a) (a[s+i]?.getD (narrow 1 0))
    rw [Nat.add_assoc d i 1,Nat.add_assoc s i 1,ih (i+1) (by omega),h.bits i (by omega)]

def transfer (s d : ℕ) (a : Bank) := a.setIfInBounds d (a[s]?.getD (narrow 1 0))

theorem transfer_spec (hs : s < a.size) (hd : d < a.size) :
    Window d (d+1) a (transfer s d a) ∧ (transfer s d a)[d]? = a[s]? := by
  refine ⟨⟨by simp [transfer],?_⟩,?_⟩
  · intro i hi
    simp only [transfer,Array.getElem?_setIfInBounds,ite_eq_left hd]
    split_ifs <;> first | rfl | omega
  · simp [transfer,Array.getElem?_setIfInBounds,hd,Array.getElem?_eq_getElem hs]

def left (s d : ℕ) (a : Bank) : ℕ → Bank × ℕ
  | 0 => (a,0)
  | k+1 =>
    let t := left s d a k
    (transfer (s+k) (d+k) t.1,t.2+2)

def right : ℕ → ℕ → Bank → ℕ → Bank × ℕ
  | _, _, a, 0 => (a,0)
  | s, d, a, k+1 =>
    let t := right (s+1) (d+1) a k
    (transfer s d t.1,t.2+2)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
