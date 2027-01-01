import MathProofs.DyadicRank.LinkedHeads
import MathProofs.DyadicRank.PackedWriter

/-! A successful decrement authorizes exactly one access. The failed
decrement terminates the scan without looking up the pointer. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth before before_spec)
open Radix.PrimeTape (retreat retreat_zero retreat_succ)
open Packed
variable {n L : ℕ}

def threshold (n p d : ℕ) :=
  let k := max (cursorWidth n) (cursorWidth p)
  !(before (narrow k d) (narrow k p)).1

theorem lookup_fit (h : Heads n) (y : Fin n) : (lookup h y).1 < 2^cursorWidth n := by
  unfold lookup unpack
  exact Fin.isLt _

theorem threshold_spec (p : ℕ) (h : Heads n) (y : Fin n) :
    threshold n p (lookup h y).1 = true ↔ p ≤ (lookup h y).1 := by
  let k := max (cursorWidth n) (cursorWidth p)
  have hd : (lookup h y).1 < 2^k :=
    (lookup_fit h y).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hp : p < 2^k :=
    (vertex_fit p).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  change (!(before (narrow k (lookup h y).1) (narrow k p)).1) = true ↔ _
  simp [before_spec,narrow_ok _ _ hd,narrow_ok _ _ hp]

theorem retreat_lt {d v : Word L} (h : (retreat d).1 = some v) : v.val < d.val := by
  cases he : d.val with
  | zero =>
    rw [retreat_zero _ he] at h
    cases h
  | succ i =>
    rw [retreat_succ _ i he] at h
    have hi : i < 2^L := (Nat.lt_succ_self _).trans (he.symm.trans_lt d.isLt)
    rw [← Option.some.inj h]
    exact (narrow_ok L i hi).trans_lt (Nat.lt_succ_self _)

/-- The borrow and link logic is independent of the image destination. -/
def foldChain {S : Type} (step : S → Fin n → S) (a : Nodes n)
    (d : Word (cursorWidth n)) (i : ℕ) (w : S) : S :=
  match _h : (retreat d).1 with
  | none => w
  | some v =>
    match nodeAt a i with
    | none => w
    | some (x,j) => foldChain step a v j (step w x)
termination_by d.val
decreasing_by exact retreat_lt _h

theorem foldChain_spec {S : Type} (step : S → Fin n → S)
    {a : Nodes n} {xs : List (Fin n)} {i : ℕ}
    (hc : Chain a i xs) (d : Word (cursorWidth n)) (hd : d.val = xs.length) (w : S) :
    foldChain step a d i w = xs.foldl step w := by
  induction xs generalizing i d w with
  | nil =>
    rw [foldChain]
    split
    · rfl
    · rename_i v hv
      rw [retreat_zero _ hd] at hv
      cases hv
  | cons x xs ih =>
    rw [Chain] at hc
    obtain ⟨_,j,hj,ht⟩ := hc
    rw [List.length_cons] at hd
    have he := retreat_succ _ xs.length hd
    have hl : xs.length < 2^cursorWidth n :=
      (Nat.lt_succ_self _).trans (hd.symm.trans_lt d.isLt)
    rw [foldChain]
    split
    · rename_i hv
      rw [he] at hv
      cases hv
    · rename_i v hv
      rw [he] at hv
      rw [← Option.some.inj hv,hj]
      exact ih ht _ (narrow_ok _ _ hl) _

def follow (stride : ℕ) (a : Nodes n) (d : Word (cursorWidth n)) (i : ℕ) (w : Row n L) :=
  foldChain (appendImage stride) a d i w

theorem follow_spec (stride : ℕ) {a : Nodes n} {xs : List (Fin n)} {i : ℕ}
    (hc : Chain a i xs) (d : Word (cursorWidth n)) (hd : d.val = xs.length) (w : Row n L) :
    follow stride a d i w = appendImages stride xs w := by
  rw [follow,foldChain_spec _ hc d hd]
  clear hc hd
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,appendImages,ih]

end DyadicRank.Sieve.Pinned.Discovery.Linked
