import MathProofs.DyadicRank.StoredPhysicalFeed

/-! Universal program validity supplies both the answer and the
cost for a packed round with explicit register numbering. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open Batch (bits)
open Radix
open StoredJet (Site Program)
open StoredNumber (Reg translated)
open StoredFile (capacity ready site)
open StoredTraffic (Image opening fetch)
open Sieve.Pinned (Rows weights entry conversion)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Tape.Formula (initial slot)
variable {n p M l b L : ℕ} {N : Route.Input n} {src u : Bank}

def query (l n M p b L : ℕ) :=
  conversion b M + fetch l n M p b + StoredRam.each n p b L + (site n p b L + label n p L)

set_option maxHeartbeats 2400000 in
theorem good {P : Program n p} (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : Image l M w u) (hs : StoredSource.Saved 0 (P.code.length+1) src 0 (translated P).code)
    (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (hP : StoredFast.Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧
      P.code.length ≤ L ∧ P.k+1 ≤ L) :
    Joint.Good (ready n p b L) (feed n p b M L (P.code.length+1) P.k l u src)
      (fun i => entry N w i.1 i.2)
      (reserve n p b L+reset n p L+opening l n M p b) (query l n M p b L) q := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  intro d hd
  let v := weights (ZMod q.val) w
  let x := initial P.k v
  let j := slot (Site n p) P.k 0
  obtain ⟨he,hc,hl,hk⟩ := hP
  obtain ⟨ha,ht,hr⟩ := sweep_spec hq P hc hl hk hs x d hd
  obtain ⟨hn,hz⟩ := rates n p hk
  dsimp only [feed]
  rw [input_eq hq w hw hi,input_fee hq w hw hi]
  refine ⟨ha,Nat.add_le_add_right (ht.trans (Nat.add_le_add_left hz _)) _,fun i => ?_⟩
  have hv : v i * (Tape.stacked j P.code x).2.1 (.inl i) = (entry N w i.1 i.2 : ZMod q.val) :=
    StoredFast.literal_correct he w i
  have hm := Bits.times_spec b hq (v i) ((Tape.stacked j P.code x).2.1 (.inl i))
  rw [hv] at hm
  have hy := (StoredBatch.ports b P hl hk).2
  obtain ⟨hx,hs'⟩ := hr (.inl i)
  dsimp only [x,j,v] at hx hm
  simp only [point,load_spec hq w hw hi,hx,hm]
  exact ⟨by trivial,Nat.add_le_add (Nat.add_le_add_left hy _)
    (hs'.trans (Nat.add_le_add_left hn _))⟩

end DyadicRank.StoredPhysical
