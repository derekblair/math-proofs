import MathProofs.DyadicRank.StoredRetainedJoin

/-! Induct with a tail of pending jobs. Its length and contents
are unknown to the reader. Only the packet cursor is passed back. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n q w h r d i a s : ℕ} [Fact q.Prime] {b : Bank} {o : Order (Fin n)}
  {G : Route.Input n} {f : Fin n → ℕ} {js : List Job} {vs : List (Fin n)}

set_option maxHeartbeats 1200000 in
theorem load_spec (hG : ∀ x, x ∉ G x) (hf : Inverse o f) (hs : Segment f vs i a)
    (hd : a ≤ 2^d) (hc : Cursor q n w h r (Raw.positioned o G) b (cuts d i a ++ js) s) :
    Sound q r G f d i a vs (load w b d i a s).tree := by
  induction d generalizing vs i a js s with
  | zero => exact tip q r 0 i a f hG (hs.length.trans_le hd)
  | succ d ih =>
    by_cases ha : a < 2
    · rw [load,ite_eq_left ha]
      exact tip q r _ _ _ f hG (hs.length.trans_le (by omega))
    rw [jobs d i a ha,List.cons_append,List.cons_append,List.append_assoc] at hc
    obtain ⟨hu,cu⟩ := hc.pop hf
    obtain ⟨hv,cv⟩ := cu.pop hf
    rw [pow_succ] at hd
    obtain ⟨sl,sr⟩ := hs.split
    have hl := ih sl (by omega) cv
    have cr := cv.skip
    rw [← load_next] at cr
    have ht := ih sr (by omega) cr
    rw [load,ite_eq_right ha]
    exact join hs hu hv (unpack_cost ..).1 (unpack_cost ..).1 hl ht

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
