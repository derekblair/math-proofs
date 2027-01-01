import MathProofs.DyadicRank.StoredRamDirect

/-! Isolate the fixed cost, per-instruction cost and per-site cost
including the CRT bus. The two address widths are retained. -/
noncomputable section
namespace DyadicRank.StoredRam
open Cache.Slots (transfer)
open Tape.Ram
open Radix
open Sieve.Pinned (conversion primeWidth wideWidth feedLimit)
open WordSieve (bound)

def setup (b a W : ℕ) :=
  initRate b a W+(W+1)+(b+2)+framePort b a W+1+framePort b a W+(W+1)

def tick (b a W : ℕ) :=
  initRate b a W+writeRate b a W+upRate b a W+framePort b a W+downRate b a W

theorem fee_eq (b a l s : ℕ) :
    fee b a l s = setup b a (width l)+l*tick b a (width l)+s*(2*transfer a b) := by
  unfold fee stageCost setup tick
  ring

def fixed (σ : PrimeTable.Screening) (b k t a W : ℕ) :=
  (σ.run 1 t).2+t*setup b a W+t*Joint.commonFee b k+PrimeTape.Shift.units b 0 t+k+t*(2*k)

def perGate (b t a W : ℕ) := t*(tick b a W+2*transfer a b)

def perSite (b k t a M : ℕ) :=
  t*(2*transfer a b)+t*(conversion b M+(2*transfer a b+Bits.productCost b))+
    (t*Joint.valueFee b k+k)+k+t*(2*k)+k+t*Joint.busWidth b k

set_option maxHeartbeats 1200000 in
theorem affine (σ : PrimeTable.Screening) (n M p L : ℕ) :
    let B := bound n M p
    let b := primeWidth B
    let k := wideWidth B
    let t := requests B
    let a := address n p L
    let W := width L
    directLimit σ n M p L ≤ fixed σ b k t a W + L*perGate b t a W + (2+p)*n*perSite b k t a M := by
  let B := bound n M p
  let b := primeWidth B
  let k := wideWidth B
  let t := requests B
  let s := (2+p)*n
  have h := Nat.mul_le_mul_left t (Nat.mul_le_mul_left (Joint.busWidth b k) (Nat.sub_le s 1))
  dsimp only [directLimit,feedLimit,Joint.limit,Joint.delivery]
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h _) _) _).trans_eq ?_
  simp only [Joint.transport,Joint.ports,common,fee_eq,each,registers,fixed,perGate,perSite,s,t,k,b,B]
  ring

end DyadicRank.StoredRam
