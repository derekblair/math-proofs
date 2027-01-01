import MathProofs.DyadicRank.StoredRetainedFamily

/-! All weighted pins and the scalar are read from the same signed
frame. No grouped-program hypothesis is left to the caller. -/
noncomputable section
namespace DyadicRank.StoredRetained.Input
open StoredBit StoredLift
open StoredBody (chain wide position certified)
variable {s : Shape} (x : Input s.n) {r : ℕ} (z : Pattern.Weight s.p s.n)

def serve := chain (x.family (s := s)) z (x.allocate (s := s)) (x.word (s := s)) s.screened

theorem certificate (h : x.Valid r s.digits) (hp : 3 ≤ s.p) :
    certified (x.family (s := s)) z (x.allocate (s := s)) (x.word (s := s)) x.G := by
  intro q hq
  obtain ⟨ha,hg,hb⟩ := s.screened_fit hq
  let : Fact q.Prime := ⟨ha⟩
  obtain ⟨_,_,_,hs,hu,_⟩ := x.compile_spec h hp hb.le (odd hg) z
  have ht := x.measured hq
  refine ⟨?_,?_,ht.trans_lt ((Batch.lt_two_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))),?_⟩
  · rw [family_at]; exact hs
  · change StoredLift.grouped (Lower.plan q x.a (x.selected (s := s) q)) x.G z
    rw [selected,dite_eq_left ha]
    exact hu
  · exact (Nat.mul_le_mul_right _ ht).trans_eq (by rw [allocate,Array.size_replicate])

theorem signed (h : x.Valid r s.digits) (hp : 3 ≤ s.p)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (j : Request s.p s.n) :
    Pins.read s.radius (x.serve (s := s) z).result (position j) = (target x.G z j,wide s) := by
  have hc := x.certificate (s := s) z h hp
  have hw : s.digits ≤ x.word (s := s) := le_max_left ..
  have he := StoredBody.chain_eq (x.family (s := s)) z _ _ x.G hw hc s.screened (fun _ hq => hq)
  unfold serve
  rw [he.2.1]
  exact StoredBody.frame_spec (x.family (s := s)) z _ _ x.G h.loopless hz hw hc j

end DyadicRank.StoredRetained.Input
