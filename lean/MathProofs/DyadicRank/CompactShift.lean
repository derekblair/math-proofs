import MathProofs.DyadicRank.CompactMove

/-! Moving down starts at the low end. Moving up starts at the high
end. In either direction each source bit survives until it is read. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Slab (Bank Window)
variable {s d n : ℕ} {a : Bank}

theorem left_spec (h : d ≤ s) (he : s+n ≤ a.size) :
    Moved s d n a (left s d a n).1 ∧ (left s d a n).2 = 2*n := by
  induction n with
  | zero => exact ⟨⟨Window.refl _ _ _,fun _ hj => by omega⟩,rfl⟩
  | succ n ih =>
    obtain ⟨m,hc⟩ := ih (by omega)
    have hs := m.frame.size
    have hr := m.frame.same (s+n) (Or.inr (by omega))
    obtain ⟨e,r⟩ := transfer_spec (a := (left s d a n).1)
      (s := s+n) (d := d+n) (by omega) (by omega)
    rw [left]
    refine ⟨⟨(m.frame.widen le_rfl (by omega : d+n ≤ d+(n+1))).trans
      (e.widen (by omega) (by omega)),?_⟩,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact r.trans hr
      · exact (e.same (d+j) (Or.inl (by omega))).trans (m.bits j hlt)
    · change (left s d a n).2 + 2 = _
      rw [hc,Nat.mul_succ]

theorem right_spec (h : s ≤ d) (he : d+n ≤ a.size) :
    Moved s d n a (right s d a n).1 ∧ (right s d a n).2 = 2*n := by
  induction n generalizing s d with
  | zero => exact ⟨⟨Window.refl _ _ _,fun _ hj => by omega⟩,rfl⟩
  | succ n ih =>
    obtain ⟨m,hc⟩ := ih (s := s+1) (d := d+1) (by omega) (by omega)
    have hs := m.frame.size
    have hr := m.frame.same s (Or.inl (by omega))
    obtain ⟨e,r⟩ := transfer_spec (a := (right (s+1) (d+1) a n).1)
      (s := s) (d := d) (by omega) (by omega)
    rw [right]
    refine ⟨⟨(m.frame.widen (Nat.le_succ d) (by omega : d+1+n ≤ d+(n+1))).trans
      (e.widen le_rfl (by omega)),?_⟩,?_⟩
    · intro j hj
      cases j with
      | zero => exact r.trans hr
      | succ j =>
        have hr' := m.bits j (by omega)
        rw [show d+1+j = d+(j+1) by omega,show s+1+j = s+(j+1) by omega] at hr'
        exact (e.same (d+(j+1)) (Or.inr (by omega))).trans hr'
    · change (right (s+1) (d+1) a n).2 + 2 = _
      rw [hc,Nat.mul_succ]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
