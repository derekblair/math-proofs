import MathProofs.DyadicRank.MomentKeyCompare

/-! In the two recursive calls restrict the old tests to their
respective domains. A single check of one more frame implements
the new requirements at every point of that domain. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset MomentShore
open Route (Input)
open MomentLevel (EqualOn halves_union)
variable {n : ℕ} {I R : Type} [DecidableEq I] [Fintype I] [CommRing R]

set_option maxHeartbeats 1200000 in
theorem draw_correct (N : Input n) (E : I → I → Prop) (he : ∀ i, ¬E i i)
    (z : I × Fin n → R) (d : ℕ) (vs : List (Fin n)) (P : ℕ → Book n)
    (A : Finset I) (fs : List (Frame n I)) (M : I → Fin n → Prop)
    (h : Ready N P d vs) (hn : vs.Nodup) (hm : EqualOn vs.toFinset (test E fs) M) :
    Same z (draw E (plan d vs P).1 A fs) (build N E d vs A M) := by
  induction d generalizing vs P A fs M with
  | zero =>
    rw [build,← end_test hm E he A]
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨hl,hr⟩ := h.split hn
    obtain ⟨hx,hy⟩ := h.children hn
    obtain ⟨nl,nr,_⟩ := shores hn
    have hu := (h 0 (Nat.succ_pos d)).1
    have h₁ : EqualOn (left vs).toFinset (test E fs) M := by
      intro i x hi
      exact hm i x (by rw [← halves_union vs]; exact mem_union_left _ hi)
    have h₂ : EqualOn (right vs).toFinset (test E fs) M := by
      intro i x hi
      exact hm i x (by rw [← halves_union vs]; exact mem_union_right _ hi)
    simp only [plan,draw,build]
    by_cases ha : A = ∅
    · rw [ite_eq_left ha,ite_eq_left ha]
      exact ⟨rfl,rfl⟩
    rw [ite_eq_right ha,ite_eq_right ha]
    refine same_loop (splits_perm A) _ _ fun B => ?_
    obtain ⟨hs,hv,hc⟩ := palette_spec hl hr (halves_union vs) B (A \ B)
    refine same_tuples hu hs hv hc _ _ fun a => ?_
    have hvalid := get_valid hs hv a
    exact same_both (ih _ _ _ _ _ hx nl (push h₁ hl hu (A \ B) (get a) hvalid))
      (ih _ _ _ _ _ hy nr (push h₂ hr hu B (get a) hvalid))

end DyadicRank.MomentKey
