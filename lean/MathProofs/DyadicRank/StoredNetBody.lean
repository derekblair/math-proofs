import MathProofs.DyadicRank.StoredNetBodyPrice
import MathProofs.DyadicRank.StoredNetScalar

/-! The decision uses the actual padded width and shore sizes.
It needs neither the rational rank promise nor the input weights. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredBuild (Wire direct direct_small)
open StoredFast (rate)
open MomentGrid (rankScale)
variable {q b n p R : ℕ} [Fact q.Prime]

def body (q : ℕ) [Fact q.Prime] (b : ℕ) (s t : Finset (Fin n)) (p R : ℕ) (hr : 1 ≤ R) :
    Net (Wire s t p p R) Unit :=
  if s.card+t.card < R^(p/2) then scalar (direct s t p p R) else moments q b s t p R hr

theorem body_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (s t : Finset (Fin n)) (hp : 3 ≤ p) (hr : 1 ≤ R) :
    (body q b s t p R hr).Valid (Coeff q) ∧
    (body q b s t p R hr).cost ≤ 20*((s.card+t.card+1)*rankScale R p*rate p b) ∧
    ∀ v : Wire s t p p R → Coeff q,
      (body q b s t p R hr).eval v () = Tape.Formula.value v (direct s t p p R) := by
  unfold body
  split
  next h =>
    obtain ⟨hs,hl⟩ := direct_small s t p p R
    exact ⟨scalar_valid _ _ hs,(scalar_cost _).trans_le (hl.trans (short_price b _ _ hr hp h)),
      scalar_eval _⟩
  next h =>
    obtain ⟨hv,hc,he⟩ := moments_spec (p := p) hq ho s t hr
    exact ⟨hv,hc.trans (long_price b hr hp (le_of_not_gt h)),he⟩

end DyadicRank.StoredNet
