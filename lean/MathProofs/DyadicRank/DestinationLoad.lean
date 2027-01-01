import MathProofs.DyadicRank.DestinationCost
import MathProofs.DyadicRank.ScratchRates

/-! All discovery and packing charges use live lengths. Retain
the two blocks and the peak, and release the index and scratch. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Route (Input)
open Scratch (padded)
open Forward (width)
variable {n : ℕ}

def price (p : ℕ) (a : Growth.Source n) (s : State n (Writer n)) :=
  if p = 0 then Neighbor.emptyFee n else
    Forward.cost n p a.raw a.used.val s.visits s.pushes s.touches
      s.sink.out.data.pos.val s.sink.out.heads.pos.val

theorem price_eq (N : Input n) (p : ℕ) :
    price p (Growth.source N p) (sweep (padded N p) p).1 = Forward.price N p := by
  by_cases hp : p = 0
  · simp only [price,Forward.price,ite_eq_left hp]
  obtain ⟨_,hw,hv,hc,ht,_,_⟩ := sweep_spec N p
  obtain ⟨he,hu⟩ := hw.lengths
  have hr := (Growth.source_spec N p).raw.trans (Forward.source_spec N hp).2
  have hd := (Growth.totals N p).1
  rw [Growth.length,ite_eq_right hp] at hd
  simp only [host,ite_eq_right hp,events_total,Forward.walks_eq,Forward.nodes_eq,
    Forward.touches_eq] at hv hc ht
  rw [price,Forward.price,ite_eq_right hp,ite_eq_right hp,hr,hd,hv,hc,ht,hu,he]

def packing (w : Writer n) :=
  Packed.packCost n (width n) w.heads.pos.val w.data.pos.val

theorem packing_eq (N : Input n) (p : ℕ) :
    packing (output N p) = (Forward.load N p).1.fee := by
  obtain ⟨he,hu⟩ := (output_spec N p).lengths
  rw [packing,he,hu,(Forward.loaded N p).2.2.1]

def load (N : Input n) (p : ℕ) :=
  let a := Growth.source N p
  let z := sweep (Growth.view a) p
  let setup := Growth.fee n a.used.val a.block.meter + Scratch.fee n p z.2.2 z.2.1
  (z.1.sink.out,price p a z.1,setup)

theorem load_eq (N : Input n) (p : ℕ) :
    load N p = (output N p,Forward.price N p,Growth.surcharge N p + Scratch.surcharge N p) := by
  obtain ⟨_,_,_,_,_,hs,hd⟩ := sweep_spec N p
  have he := price_eq N p
  unfold padded at hs hd he
  simp only [load,output,padded,he,hd,hs,Growth.surcharge,Scratch.surcharge]

end DyadicRank.Sieve.Pinned.Discovery.Destination
