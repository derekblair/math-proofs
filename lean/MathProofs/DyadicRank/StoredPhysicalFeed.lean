import MathProofs.DyadicRank.StoredPhysicalRates

/-! A feed takes its initial data through the packed input port.
It needs only a record count and register suffix size at playback. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open Batch (bits)
open Radix.Joint (Feed)
open StoredJet (Site)
open StoredNumber (Reg)
open StoredTraffic (load load_eq Image)
open Sieve.Pinned (Rows conversion convertWeight_spec weights)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Tape.Formula (initial)
open Tape.Words (regs)
open Cache.Slots (transfer)
variable {n p l M q b : ℕ} {u : Bank}

def input (n p k l M b q : ℕ) (u : Bank) : Reg n p k → ℕ :=
  Sum.elim (fun i => (load l M b q u i).1) (fun _ => 0)

def point (n p k l M b q L : ℕ) (u d : Bank) (i : Site n p) :=
  let v := StoredNumber.read (bits (StoredFile.capacity n p b L)) b d (.inl i : Reg n p k)
  let z := load l M b q u i
  let t := Bits.times b q z.1 b v.1
  (t.1,z.2+(2*transfer (StoredNumber.width n p k) b+t.2)+v.2)

def feed (n p b M L m k l : ℕ) (u src : Bank) : Feed (Site n p) (Bank × Bank) :=
  fun q d =>
    let y := sweep b q.val L m (input n p k l M b q.val u) src d
    ⟨point n p k l M b q.val L u y.1,
      y.2.2 + ∑ i : Site n p, (load l M b q.val u i).2,(y.1,y.2.1)⟩

theorem load_spec [Fact q.Prime] (hq : q ≤ 2^b) (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : Image l M w u) (i : Site n p) :
    load l M b q u i =
      ((weights (ZMod q) w i).val,conversion b M+StoredTraffic.fetch l n M p b) := by
  rw [load_eq hq w hw hi,convertWeight_spec hq w hw]

theorem input_eq [Fact q.Prime] (hq : q ≤ 2^b) (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : Image l M w u) (k : ℕ) :
    input n p k l M b q u = regs (initial k (weights (ZMod q) w)) := by
  funext j
  cases j <;> simp [input,regs,initial,load_spec hq w hw hi]

theorem input_fee [Fact q.Prime] (hq : q ≤ 2^b) (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : Image l M w u) :
    (∑ i : Site n p, (load l M b q u i).2) = StoredTraffic.opening l n M p b := by
  simp only [load_spec hq w hw hi,Finset.sum_const,Finset.card_univ,StoredTraffic.card,
    Nat.nsmul_eq_mul,StoredTraffic.opening]

end DyadicRank.StoredPhysical
