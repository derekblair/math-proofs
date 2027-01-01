import MathProofs.DyadicRank.MomentWireOutput

/-! Capacity for the prime bank and final words is the larger of
their two sizes. The recovered answer comes from the final tape. -/
noncomputable section
namespace DyadicRank.MomentWire
open Cache (readInts)
open Sieve Sieve.Pinned
open MomentSingle (Expr Agrees)
variable {n p K L : ℕ}

def ioMoves (n M p : ℕ) := 3*seedBits n M p + 6*answerBits n M p

set_option maxHeartbeats 1000000 in
theorem serve_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (f : Expr n p) (ha : Agrees f N) (hf : Tape.Ram.SimpleFormula f)
    (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    {s t : Cells} (hs : space n K L M p ≤ s.length) (ht : port n M p ≤ t.length) :
    let y := serve K L M f w s t
    readInts (Role p) (Fin n) y.data = Matrix.of (Pinned.entry N w) ∧
      y.data.size = (2+p)*n ∧ y.tape = dump (word _) y.data ++ t.drop (answerBits n M p) ∧
      y.tape.length = t.length ∧
      y.cost ≤ MomentSingle.charge n L M p + overhead n K L M p + ioMoves n M p := by
  obtain ⟨hi,ho⟩ := max_le_iff.mp ht
  have hz : (seed n M p t).2 = 3*seedBits n M p := sample_cost hi
  obtain ⟨he,hy,hc⟩ := staged_spec o N hn M f ha hf hp hk hl w hm hw hs (seed n M p t).1
  obtain ⟨hd,hb,htape,hcost⟩ := flush_eq hy ho
  dsimp only [serve]
  rw [hd,hz,hcost]
  exact ⟨he,hy,hb,htape,Nat.add_le_add_right hc _⟩

end DyadicRank.MomentWire
