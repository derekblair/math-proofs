import MathProofs.DyadicRank.StoredBiasIndex
import MathProofs.DyadicRank.StoredFastSigned

/-! Fill the destination from the biased words. The source lookup
is on the staged word interface, indexed by the measured decoder. -/
noncomputable section
namespace DyadicRank.StoredBias
open Arena (Word)
open Batch (bits lt_two_pow)
open Cache (readInt)
open Cache.Slots (transfer)
open MomentPacked (view seed_spec)
open StoredBatch.Packed (port copy_eq)
open StoredJet (Site)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p j h : ℕ} {a : Bank}

def price (j n p h : ℕ) := StoredFast.outCost j ((2+p)*n) h + indexCost n p

def store (j h : ℕ) (y : Site n p → Word (h+1)) (a : Bank) :=
  let s := (2+p)*n
  let A := bits (j+s*(h+1))
  let f := fun i : Fin s => y (locate i).1
  let u := MomentPacked.Cursor.fill A j f a s
  (u.1,MomentStream.price A u + s*transfer (bits s) (h+1) +
    ∑ i : Fin s, (locate i).2)

def answer (j h : ℕ) (a : Bank) (i : Site n p) :=
  readInt (view j ((2+p)*n) (h+1) a (number i))

theorem store_spec (y : Site n p → Word (h+1))
    (ha : j+(2+p)*n*(h+1) ≤ a.size) :
    let t := store j h y a
    Window j (j+(2+p)*n*(h+1)) a t.1 ∧
      (∀ i : Site n p, answer j h t.1 i = readInt (y i)) ∧
      t.2 = (2+p)*n*price j n p h := by
  let s := (2+p)*n
  let f := fun i : Fin s => y (locate i).1
  obtain ⟨hw,hv,_⟩ := seed_spec (k := j) (a := a) f ha
  have he := copy_eq (k := j) (n := s) (w := h+1) (lt_two_pow (j+s*(h+1))) f a s le_rfl
  simp only [store]
  rw [he]
  refine ⟨hw,?_,?_⟩
  · intro i
    change readInt (view j s (h+1) (MomentPacked.seed j f a).1 (number i)) = _
    rw [hv]
    simp only [f,locate_number]
  · simp only [MomentStream.price,price,StoredFast.outCost,port,locate_fee,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,s]
    ring

end DyadicRank.StoredBias
