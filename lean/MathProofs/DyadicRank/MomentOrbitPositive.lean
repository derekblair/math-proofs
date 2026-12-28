import MathProofs.DyadicRank.MomentOrbitCheck

/-! A nonzero source key at an eligible vertex travels to another
eligible nonzero source key. In particular the affine fee applies. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sieve Finset Sieve.Pinned
variable {n p M : ℕ} {N : Input n} {w : Rows n p} {e : Equiv.Perm (Fin n)}

theorem weight_iterate (he : Preserves N w e) (j : Role p) (x : Fin n) (k : ℕ) :
    w j x = w j ((e : Fin n → Fin n)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (he.2 j _)

theorem out_iterate (he : Preserves N w e) (x : Fin n) (k : ℕ) :
    (pinDegrees N).outCount x ≤ (pinDegrees N).outCount ((e : Fin n → Fin n)^[k] x) := by
  have step (y : Fin n) : (pinDegrees N).outCount y ≤ (pinDegrees N).outCount (e y) := by
    have hs : (N y).toFinset.image e ⊆ (N (e y)).toFinset := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact List.mem_toFinset.mpr ((he.1 y v).mp (List.mem_toFinset.mp hv))
    exact (card_image_of_injective (N y).toFinset e.injective).symm.trans_le (card_le_card hs)
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step _)

theorem orbitPins_pos (hw : ∀ j, small M (w j)) (hg : pinGate (pinDegrees N) M w = true)
    (e : Equiv.Perm (Fin n)) :
    0 < (orbitPins (pinDegrees N) M w (orbitKey N w e)).card := by
  obtain ⟨x,hx,hw'⟩ := ((pinGate_iff _ hw).mp hg).2.2 (.inl false)
  change x ∈ aboveCount (pinDegrees N).outCount p at hx
  have hd : p ≤ (pinDegrees N).outCount x := (mem_filter.mp hx).2
  have ha : p ≤ (pinDegrees N).outCount (orbitKey N w e x) ∧ w (.inl false) (orbitKey N w e x) ≠ 0 := by
    unfold orbitKey
    split
    · rename_i h
      have he := (orbitTest_iff N w e).mp h
      obtain ⟨i,hi⟩ : ∃ i : ℕ, leastImage e x = (e : Fin n → Fin n)^[i] x := jumps_hit e _ _
      rw [hi,← weight_iterate he (.inl false) x i]
      exact ⟨hd.trans (out_iterate he x i),hw'⟩
    · exact ⟨hd,hw'⟩
  refine card_pos.mpr ⟨(.inl false,orbitKey N w e x),mem_filter.mpr
    ⟨mem_filter.mpr ⟨(keys_iff hw _).mpr ⟨ha.2,rfl⟩,?_⟩,(orbitKey_spec N w e).1 x⟩⟩
  exact mem_filter.mpr ⟨mem_univ _,ha.1⟩

end DyadicRank.Cache.Slots.Deferred.Direct
