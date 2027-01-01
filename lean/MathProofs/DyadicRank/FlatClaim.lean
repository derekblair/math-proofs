import MathProofs.DyadicRank.FlatTrace
import MathProofs.DyadicRank.CompactClaim

/-! Run the space check before constructing the temporary page.
The only pool input is the physical bank and its layout parameters. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Route (Input)
open Slab (Bank)
variable {n k m c : ℕ} {a : Pool m c} {b : Bank}

def gate (k m c : ℕ) (b : Bank) (w : ℕ) :=
  let j := findGap k c b m 0
  let z := tally k c b m
  (decide (0 < w ∧ j.1 < m ∧ z.1+w ≤ c),j.2+z.2)

theorem Image.gate_eq (h : Image k a b) (w : ℕ) :
    gate k m c b w = a.gate w := by
  simp only [gate,h.gap_eq,h.tally_eq le_rfl,Compaction.gate_eq,Pool.Room,Pool.scanCost]

def claimHere (k m c : ℕ) (b : Bank) (N : Input n) (p : ℕ) :
    (Option (ℕ × ℕ × ℕ) × Bank) × ℕ :=
  let g := gate k m c b (pageWidth n)
  if g.1 then
    match provision n (universal n) with
    | none => ((none,b),g.2)
    | some (u,f) =>
      match acquire u 0 N p with
      | (none,_) => ((none,b),g.2+f)
      | (some bill,v) =>
        let t := insert k m c b (encodePage v)
        ((t.1.1.map (fun i => (i,bill)),t.1.2),g.2+f+t.2)
  else ((none,b),g.2)

theorem Image.refused (h : Image k a b) (hr : ¬ a.Room (pageWidth n))
    (N : Input n) (p : ℕ) : claimHere k m c b N p = ((none,b),a.scanCost) := by
  simp only [claimHere,h.gate_eq,Compaction.gate_eq,decide_eq_true_eq,ite_eq_right hr]

theorem Image.claim_eq (h : Image k a b) (hr : a.Room (pageWidth n))
    (N : Input n) (p : ℕ) :
    let t := claimHere k m c b N p
    let q := claim a N p
    t.1.1 = q.1.1 ∧ t.2 = q.2 ∧ Changed k b t.1.2 q.1.2 := by
  obtain ⟨u,he,hu,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hu).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨v,_,ha,_⟩ := page_acquire hu hz N p
  obtain ⟨hi,hp,e⟩ := h.insert_eq (encodePage v)
  simp only [claimHere,claim,h.gate_eq,Compaction.gate_eq,decide_eq_true_eq,ite_eq_left hr,
    he,ha,hi,hp]
  exact ⟨trivial,trivial,e⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
