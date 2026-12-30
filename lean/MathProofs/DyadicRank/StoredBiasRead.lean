import MathProofs.DyadicRank.StoredBiasAddress
import MathProofs.DyadicRank.StoredBiasStore

/-! Optional random access after the write. This charge applies to
a single query and is separate from the production of the bank. -/
noncomputable section
namespace DyadicRank.StoredBias
open StoredJet (Site)
open Batch (bits lt_two_pow)
open MomentPacked.Cursor (readAt get_eq)
open StoredBatch.Packed (port)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p : ℕ}

def offset (i : Site n p) : Fin ((2+p)*n) × ℕ :=
  let u := flatten i
  (⟨u.1, by change (flatten i).1 < _; rw [flatten_eq]; exact (number i).isLt⟩,u.2)

theorem offset_eq (i : Site n p) : offset i = (number i,addressCost n p) := by
  have h := congrArg Prod.snd (flatten_eq i)
  exact Prod.ext (Fin.ext (congrArg Prod.fst (flatten_eq i))) h

def read (j h : ℕ) (a : Bank) (i : Site n p) :=
  let A := bits (j+(2+p)*n*(h+1))
  let r := offset i
  let u := readAt A j (h+1) r.1 a
  (Cache.readInt u.1,r.2+MomentStream.price A u)

theorem read_eq (j h : ℕ) (a : Bank) (i : Site n p) :
    read j h a i = (answer j h a i,addressCost n p +
      port (bits (j+(2+p)*n*(h+1))) ((2+p)*n) (h+1)) := by
  simp only [read,offset_eq,get_eq _ _ (lt_two_pow (j+(2+p)*n*(h+1))),
    MomentStream.price,answer,port]

end DyadicRank.StoredBias
