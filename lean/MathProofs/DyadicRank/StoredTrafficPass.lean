import MathProofs.DyadicRank.StoredTrafficWrite

/-! Rewrite a column in place, charging both packed accesses and the
client's actual fee. The cursor steps from zero through the column.
The prefix invariant keeps the untouched suffix available for reads. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word)
open Batch (bits)
open MomentPacked.Cursor (readAt writeAt)
open StoredBatch.Packed (port)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {s k : ℕ}

abbrev Action (s k : ℕ) := Fin s → Word k → Word k × ℕ

def stride (l s k : ℕ) :=
  2*port (bits (l+s*k)) s k + (2*bits s+2)

def walk (l : ℕ) (f : Action s k) (a : Bank) : ℕ → Bank × ℕ
  | 0 => (a,0)
  | j+1 =>
    let u := walk l f a j
    if hj : j < s then
      let i : Fin s := ⟨j,hj⟩
      let A := bits (l+s*k)
      let r := readAt A l k i u.1
      let y := f i r.1
      let z := writeAt A l i y.1 u.1
      (z.1,u.2+(MomentStream.price A r+MomentStream.price A z+(2*bits s+2))+y.2)
    else u

def subtotal (g : Fin s → ℕ) (j : ℕ) := ∑ i : Fin s, if i.val < j then g i else 0

theorem subtotal_next (g : Fin s → ℕ) (j : Fin s) :
    subtotal g (j.val+1) = subtotal g j.val + g j := by
  have he (i : Fin s) :
      (if i.val < j.val+1 then g i else 0) =
        (if i.val < j.val then g i else 0) + (if j = i then g i else 0) := by
    by_cases h : j = i
    · subst i
      simp
    · have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
      rw [ite_eq_right h]
      split_ifs <;> omega
  simp only [subtotal,he,Finset.sum_add_distrib]
  <;> simp

theorem subtotal_full (g : Fin s → ℕ) : subtotal g s = ∑ i, g i := by
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.isLt

end DyadicRank.StoredTraffic
