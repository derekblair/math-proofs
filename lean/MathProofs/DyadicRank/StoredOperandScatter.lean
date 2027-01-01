import MathProofs.DyadicRank.StoredLayerMap
import MathProofs.DyadicRank.StoredPathView

/-! A live column has a word per vertex. Only the shore is written.
The opposite entries can retain arbitrary bits from a previous cut. -/
noncomputable section
namespace DyadicRank.StoredOperand
open Batch (bits lt_two_pow)
open Arena (narrow narrow_ok)
open MomentPacked (view edit_spec)
open MomentPacked.Cursor (writeAt readAt set_eq get_eq)
open MomentStream (price)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n b q : ℕ} {m : Bank}

def cell (n b : ℕ) := StoredBatch.Packed.port (bits (n*b)) n b

def Image (b : ℕ) (xs : List (Fin n)) (f : Fin n → ZMod q) (m : Bank) :=
  n*b ≤ m.size ∧ ∀ x ∈ xs, (view 0 n b m x).val = (f x).val

def scatter (b : ℕ) (f : Fin n → ZMod q) : List (Fin n) → Bank → Bank × ℕ
  | [], d => (d,0)
  | x::xs, d =>
    let a := scatter b f xs d
    let u := writeAt (bits (n*b)) 0 x (narrow b (f x).val) a.1
    (u.1,a.2+price (bits (n*b)) u)

theorem scatter_spec [NeZero q] (hq : q ≤ 2^b) (f : Fin n → ZMod q)
    (xs : List (Fin n)) (hm : n*b ≤ m.size) :
    let z := scatter b f xs m
    Window 0 (n*b) m z.1 ∧ Image b xs f z.1 ∧ z.2 = xs.length*cell n b := by
  induction xs with
  | nil =>
    refine ⟨Window.refl _ _ _,⟨hm,by simp⟩,?_⟩
    simp [scatter]
  | cons x xs ih =>
    obtain ⟨hw,hi,hc⟩ := ih
    have ha : 0+n*b < 2^bits (n*b) := by rw [Nat.zero_add]; exact lt_two_pow _
    obtain ⟨ht,he⟩ := edit_spec (k := 0) (a := (scatter b f xs m).1)
      x (narrow b (f x).val) (by rw [Nat.zero_add]; exact hi.1)
    rw [Nat.zero_add] at ht
    simp only [scatter,set_eq _ _ _ ha,hc,List.length_cons,Nat.succ_mul]
    refine ⟨hw.trans ht,⟨hi.1.trans_eq ht.size.symm,?_⟩,rfl⟩
    intro i h
    rw [he]
    by_cases e : i = x
    · subst i
      rw [Function.update_self]
      exact narrow_ok _ _ ((f x).val_lt.trans_le hq)
    · rw [Function.update_of_ne e]
      exact hi.2 i ((List.mem_cons.mp h).resolve_left e)

def read (b : ℕ) (m : Bank) (x : Fin n) :=
  let a := readAt (bits (n*b)) 0 b x m
  (a.1.val,price (bits (n*b)) a)

theorem read_spec {xs : List (Fin n)} {f : Fin n → ZMod q}
    (h : Image b xs f m) {x : Fin n} (hx : x ∈ xs) :
    read b m x = ((f x).val,cell n b) := by
  have ha : 0+n*b < 2^bits (n*b) := by rw [Nat.zero_add]; exact lt_two_pow _
  dsimp only [read]
  rw [get_eq x m ha]
  exact Prod.ext (h.2 x hx) rfl

end DyadicRank.StoredOperand
