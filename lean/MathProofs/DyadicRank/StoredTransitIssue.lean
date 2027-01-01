import MathProofs.DyadicRank.StoredTransitBudget
import MathProofs.DyadicRank.StoredCoeffSigned

/-! One local write, repeated transport and one signed write.
The caller never needs the local source again after close.
Return its bank as dirty playback space of unchanged length. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Batch (bits)
open StoredJet (Program)
open StoredSink (State prepare prepare_spec price width_le)
open StoredLayer (share footprint flowRate provision)
open StoredSource (capacity)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b L : ℕ} {P : Program (n+n) p}

structure Output (L : ℕ) where
  source : State (L+1)
  frames : Bank
  last : ℕ
  extra : ℕ

def allowance (n p L : ℕ) :=
  let J := share p L
  let B := bits L
  price (n+n) p J + provision p L + 6*J + reserve n p L + p*(2*B*B+B)

def Correct (Q : Program n p) (x y : Bank) (v : Output L) : Prop :=
  v.source = prepare L Q x ∧ v.frames.size = y.size ∧ v.last = Q.k ∧
    v.extra ≤ allowance n p L

theorem wiring_le (hf : footprint P ≤ share p L) {w : ℕ} (hw : w ≤ 5*P.k*flowRate P.k) :
    w ≤ provision p L := by
  have hk : P.k+1 ≤ share p L := by unfold footprint at hf; omega
  have hc : flowRate P.k ≤ 2*bits (share p L)+7 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Batch.bits_mono hk)) _
  exact hw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 5 ((Nat.le_succ _).trans hk)) hc)

set_option maxHeartbeats 1800000 in
def issue (a : Fin n) (P : Program (n+n) p) (hp : 3 ≤ p) (hb : 1 ≤ b)
    (hl : (StoredPad.reduce a P).code.length ≤ L) (hk : (StoredPad.reduce a P).k+1 ≤ L)
    (x y : Bank) (hy : StoredBatch.Packed.space n p b L ≤ y.size)
    (s : State (share p L+1)) (hs : s = prepare (share p L) P y)
    (w c : ℕ) (hw : w ≤ 5*P.k*flowRate P.k) (hc : c ≤ 6*P.k) :
    {v : Output L // Correct (StoredPad.reduce a P) x y v} := by
  have hf := StoredLayer.call_share a P hl
  have hu : footprint P ≤ share p L := hf
  have hd := (reuse hp hb hu).trans hy
  have h₁ : P.code.length ≤ share p L := by unfold footprint at hu; omega
  have h₂ : P.k+1 ≤ share p L := by unfold footprint at hu; omega
  let z := capture s hs h₁ h₂ hd
  let out := close a z L x
  let v := measure (bits L) (start n p P.k) p
  refine ⟨⟨out.1,s.bank,v.1-1,s.cost+w+c+out.2+v.2⟩,?_⟩
  have he := close_eq a z L x
  have hv := size_eq a P hp hu hk
  have ht := fee_le z hu rfl (width_le n p hk)
  obtain ⟨hwin,_,_,hcost⟩ := prepare_spec P h₁ h₂ hd
  have hcol := hc.trans (Nat.mul_le_mul_left 6 ((Nat.le_succ _).trans h₂))
  dsimp only [Correct,out,v]
  rw [he,hv,hs]
  exact ⟨rfl,hwin.size,Nat.add_sub_cancel _ _,
    Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hcost (wiring_le hu hw)) hcol) ht) _⟩

end DyadicRank.StoredTransit
