import MathProofs.DyadicRank.StoredTrafficLedger

/-! Keep the modulus in one wide word. Store the shifted residues in
a dirty bit interval, one k-bit word per site. Initialize just that
interval and carry the feed's own workspace unchanged into round one. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredJet (Site)
open StoredBias (locate indexCost)
open StoredBatch.Packed (port copy_eq)
open Radix.Joint (Frame start)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {W : Type} {n p k l : ℕ} {a : Bank}

structure State (W : Type) (k : ℕ) where
  modulus : Word k
  bank : Bank
  work : W
  fee : ℕ

def first (l n p k : ℕ) :=
  let s := (2+p)*n
  s*port (bits (l+s*k)) s k

def roundFee (l n p k : ℕ) :=
  let s := (2+p)*n
  s*(stride l s k+indexCost n p)

structure Holds (l t : ℕ) (a : Bank) (u : State W k) (s : Frame (Site n p) W) : Prop where
  outer : Window l (l+(2+p)*n*k) a u.bank
  work : u.work = s.work
  modulus : u.modulus.val = s.modulus
  value : ∀ j : Fin ((2+p)*n),
    (MomentPacked.view l ((2+p)*n) k u.bank j).val = (s.slots (locate j).1).value
  fee : u.fee = bill s + first l n p k + t*roundFee l n p k

def beginState (l n p k : ℕ) (w : W) (a : Bank) : State W k :=
  let s := (2+p)*n
  let A := bits (l+s*k)
  let v := MomentPacked.Cursor.fill A l (fun _ : Fin s => narrow k 0) a s
  ⟨narrow k 1,v.1,w,MomentStream.price A v⟩

theorem begin_spec (w : W) (ha : l+(2+p)*n*k ≤ a.size) (hk : 1 < 2^k) :
    Holds l 0 a (beginState l n p k w a) (start (Site n p) w) := by
  let s := (2+p)*n
  let f := fun _ : Fin s => narrow k 0
  obtain ⟨hw,hv,_⟩ := MomentPacked.seed_spec (k := l) f ha
  have he := copy_eq (k := l) (n := s) (w := k) (lt_two_pow (l+s*k)) f a s le_rfl
  dsimp only [beginState]
  rw [he]
  refine ⟨hw,rfl,narrow_ok _ _ hk,fun j => ?_,?_⟩
  · change (MomentPacked.view l s k (MomentPacked.seed l f a).1 j).val = 0
    rw [hv]
    exact narrow_ok _ _ (by positivity)
  · simp only [bill,start,MomentStream.price,first,port,s,Nat.add_zero,Finset.sum_const_zero]
    <;> ring

end DyadicRank.StoredTraffic
