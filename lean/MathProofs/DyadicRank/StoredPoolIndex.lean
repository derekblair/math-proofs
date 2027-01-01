import MathProofs.DyadicRank.StoredOrderPlace

/-! The directory contains absolute bit addresses. Rows and cells
remain usable after writes at or above the cut, in any pool order. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch)
open Lookup (Packed)

def block (N : Rows) (x : ℕ) := (N x).length :: N x

def ptr (dir w x : ℕ) (b : Bank) := (fetch w (dir+w*x) b).1.val

structure Index (N : Rows) (xs : List ℕ) (dir w cut : ℕ) (b : Bank) : Prop where
  cell : ∀ x ∈ xs, dir+w*x+w ≤ cut
  rows : ∀ x ∈ xs, Packed (ptr dir w x b) w b (block N x)
  ends : ∀ x ∈ xs, ptr dir w x b+w*(block N x).length ≤ dir
  le : dir ≤ cut

variable {N : Rows} {xs ys : List ℕ} {dir w cut lo hi : ℕ} {b c : Bank}

theorem Index.restrict (h : Index N xs dir w cut b) (hs : ys ⊆ xs) :
    Index N ys dir w cut b :=
  ⟨fun x hx => h.cell x (hs hx),fun x hx => h.rows x (hs hx),
    fun x hx => h.ends x (hs hx),h.le⟩

theorem Index.keep (h : Index N xs dir w cut b) (e : Window lo hi b c) (hl : cut ≤ lo) :
    Index N xs dir w cut c := by
  have he (x) (hx : x ∈ xs) : ptr dir w x c = ptr dir w x b :=
    congrArg Fin.val (e.read (k := dir+w*x) (w := w) (.inl ((h.cell x hx).trans hl)))
  refine ⟨h.cell,?_,?_,h.le⟩
  · intro x hx
    rw [he x hx]
    exact (h.rows x hx).keep e (.inl ((h.ends x hx).trans (h.le.trans hl)))
  · intro x hx
    rw [he x hx]
    exact h.ends x hx

theorem blocked (N : Rows) (x : ℕ) (xs : List ℕ) :
    Emit.serial N (x :: xs) = block N x ++ Emit.serial N xs := rfl

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
