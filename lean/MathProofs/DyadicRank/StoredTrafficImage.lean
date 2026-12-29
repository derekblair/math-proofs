import MathProofs.DyadicRank.StoredOnceWrite

/-! External signed weights in role-major order, with a low sign bit.
The optional packer takes the signed magnitudes as supplied fields.
The input bank is read-only throughout reconstruction. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word narrow)
open Batch (bits)
open Radix.PrimeTape (concatWord)
open StoredJet (Site)
open StoredBias (number store price)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p l M : ℕ} {a : Bank}

def sign (z : ℤ) : Word 1 := if z < 0 then ⟨1,by decide⟩ else ⟨0,by decide⟩

def field (h : ℕ) (z : ℤ) : Word (h+1) := concatWord (narrow h z.natAbs) (sign z)

def top (l n M p : ℕ) := l+(2+p)*n*(bits M+1)

def Image (l M : ℕ) (w : Rows n p) (a : Bank) :=
  top l n M p ≤ a.size ∧ ∀ i : Site n p,
    MomentPacked.view l ((2+p)*n) (bits M+1) a (number i) = field (bits M) (w i.1 i.2)

def pack (l M : ℕ) (w : Rows n p) (a : Bank) :=
  store l (bits M) (fun i : Site n p => field (bits M) (w i.1 i.2)) a

theorem pack_spec (w : Rows n p) (ha : top l n M p ≤ a.size) :
    let y := pack l M w a
    Window l (top l n M p) a y.1 ∧ Image l M w y.1 ∧
      y.2 = (2+p)*n*price l n p (bits M) := by
  obtain ⟨hu,hi,hc⟩ := StoredBias.store_spec (j := l)
    (fun i : Site n p => field (bits M) (w i.1 i.2)) ha
  have inj {h : ℕ} (x y : Word (h+1)) (he : Cache.readInt x = Cache.readInt y) : x = y := by
    unfold Cache.readInt at he
    apply Fin.ext
    omega
  exact ⟨hu,⟨ha.trans_eq hu.size.symm,fun i => inj _ _ (hi i)⟩,hc⟩

end DyadicRank.StoredTraffic
