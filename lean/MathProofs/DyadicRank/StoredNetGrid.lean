import MathProofs.DyadicRank.StoredNetGridRun
import MathProofs.DyadicRank.StoredNetGridPrice

/-! Rectangular multiplication from one shared batch of padded
rank-48 products. The count charges both tables and every square. -/
noncomputable section
namespace DyadicRank.StoredNet
open Tape.Formula (value)
open StoredBuild (addAll_eq)

def grid (q : ℕ) [Fact q.Prime] (b d z e : ℕ) (hd : 0 < d) :
    Net ((Fin d × Fin z) ⊕ (Fin z × Fin e)) (Fin d × Fin e) :=
  ((table (gridPorts d z e)).seq (square (GridBatch d z e) q b (Nat.clog 4 d))).seq
    (table (gridSum hd z e))

set_option maxHeartbeats 1200000 in
theorem grid_spec {q b d z e S : ℕ} [Fact q.Prime] (hq : q ≤ 2^b)
    (ho : (16 : ZMod q) ≠ 0) (hd : 0 < d) (hz : z ≤ S) :
    (grid q b d z e hd).Valid (DualNumber (ZMod q)) ∧
    (grid q b d z e hd).cost ≤ 10*StoredFast.gridCost b d d S e + d*e ∧
    ∀ (v : (Fin d × Fin z) ⊕ (Fin z × Fin e) → DualNumber (ZMod q)) (i : Fin d) (j : Fin e),
      (grid q b d z e hd).eval v (i,j) = ∑ k, v (.inl (i,k)) * v (.inr (k,j)) := by
  obtain ⟨ha,hu⟩ := table_spec (Coeff q) (gridPorts d z e) gridPorts_small
  obtain ⟨hb,hv,he⟩ := square_spec (GridBatch d z e) hq ho (Nat.clog 4 d)
  obtain ⟨hc,hw⟩ := table_spec (Coeff q) (gridSum hd z e) (gridSum_small hd z e)
  unfold grid
  refine ⟨(ha.seq hb).seq hc,?_,?_⟩
  · rw [Net.seq_cost,Net.seq_cost]
    exact (Nat.add_le_add (Nat.add_le_add hu hv) hw).trans (grid_price b hd hz e)
  · intro v i j
    rw [Net.seq_eval,Net.seq_eval,table_eval,gridSum,addAll_eq]
    simp only [value,he,table_eval]
    exact grid_dot hd v i j

end DyadicRank.StoredNet
