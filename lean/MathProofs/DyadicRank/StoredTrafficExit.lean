import MathProofs.DyadicRank.StoredTrafficScan

/-! The exit read computes the slot address explicitly. Combine that
read with the final bias adder, preserving every local fee. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word)
open Batch (bits lt_two_pow)
open MomentPacked.Cursor (readAt get_eq)
open StoredJet (Site)
open StoredBias (addressCost offset offset_eq number locate_number invert encode «seal»)
open StoredBatch.Packed (port)
open Radix.Joint (Frame)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {W : Type} {n p l k t : ℕ} {a : Bank}

def exitFee (l n p k : ℕ) :=
  addressCost n p + port (bits (l+(2+p)*n*k)) ((2+p)*n) k

def observe (l k : ℕ) (a : Bank) (i : Site n p) :=
  let j := offset i
  let A := bits (l+(2+p)*n*k)
  let u := readAt A l k j.1 a
  (u.1.val,j.2+MomentStream.price A u)

theorem observe_eq {u : State W k} {s : Frame (Site n p) W}
    (hu : Holds l t a u s) (i : Site n p) :
    observe l k u.bank i = ((s.slots i).value,exitFee l n p k) := by
  have he := hu.value (number i)
  rw [locate_number] at he
  simp only [observe,offset_eq,get_eq _ _ (lt_two_pow (l+(2+p)*n*k)),
    he,MomentStream.price,exitFee,port]

def premium (l n p k t : ℕ) :=
  first l n p k + t*roundFee l n p k + (2+p)*n*exitFee l n p k

def finish (n p l h B : ℕ) (u : State W k) : (Site n p → Word (h+1)) × ℕ :=
  let m := invert h B
  let y := fun i : Site n p =>
    let v := observe l k u.bank i
    let x := encode h m.1 v.1
    (x.1,v.2+x.2)
  (fun i => (y i).1,u.fee+(∑ i, (y i).2)+m.2)

theorem card (n p : ℕ) : Fintype.card (Site n p) = (2+p)*n := by
  simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_bool]

theorem finish_spec (h B : ℕ) {u : State W k} {s : Frame (Site n p) W}
    (hu : Holds l t a u s) :
    let x := finish n p l h B u
    let y := «seal» h B s
    x.1 = y.1 ∧ x.2 = y.2 + premium l n p k t := by
  refine ⟨funext fun i => ?_,?_⟩
  · simp only [finish,observe_eq hu,«seal»]
  · simp only [finish,observe_eq hu,«seal»,hu.fee,bill,premium,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,card,Nat.nsmul_eq_mul]
    ac_rfl

end DyadicRank.StoredTraffic
