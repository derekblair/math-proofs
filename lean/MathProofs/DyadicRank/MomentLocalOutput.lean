import MathProofs.DyadicRank.MomentLocalPrice

/-! The writer uses neither a rank certificate nor the table of
local bounds. Both tests below are hypotheses for its analysis. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open MomentWire (Cells need port run dump word answerBits)
open Cache (readInts)
open Sieve Sieve.Pinned
open Route (Input)
variable {n r p : ℕ}

set_option maxHeartbeats 1000000 in
theorem run_fast (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Fits o N r p) {s t : Cells}
    (hs : need o N M p ≤ s.length) (ht : port n M p ≤ t.length) :
    let y := run o N M w s t
    (∃ z, y.1 = some z ∧ readInts (Role p) (Fin n) z.data = Matrix.of (Pinned.entry N w) ∧
      z.data.size = (2+p)*n ∧ z.tape = dump (word _) z.data ++ t.drop (answerBits n M p) ∧
      z.tape.length = t.length) ∧
    y.2 ≤ quota n (Arena.entries N) r p *
      rankRate (bits n) (bits (Arena.entries N)) (bits r) (bits M) p := by
  obtain ⟨hy,hc⟩ := MomentWire.run_spec o N hn M w hm hw (factor_size o N h) hs ht
  exact ⟨hy,hc.trans (rank_price n (Arena.entries N) (bits M) hr hp)⟩

theorem rank_space (o : Order (Fin n)) (N : Input n) (M : ℕ)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Fits o N r p) :
    let z := quota n (Arena.entries N) r p*(4*stretch (bits n) p)
    need o N M p ≤ z*workRate (bits n) (bits n+1+bits (factor n (Arena.entries N) r p)) (bits M) p ∧
      port n M p ≤ z*ioRate (bits n) (bits M) p := by
  have hn := (quota_base n (Arena.entries N) hr hp).1.trans
    (Nat.le_mul_of_pos_right _ (show 0 < 4*stretch (bits n) p by
      unfold stretch growth MomentTrace.scale; positivity))
  exact ⟨(MomentWire.need_le o N M p (factor_size o N h)).trans
    (work_le hn (factor_limit n (Arena.entries N) hr hp) _ _ _),
    (MomentWire.port_le n M p).trans (io_le hn _ _ _)⟩

end DyadicRank.MomentLocal
