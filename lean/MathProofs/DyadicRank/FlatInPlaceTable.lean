import MathProofs.DyadicRank.FlatInPlaceCell

/-! Rewrite the high cells first. The returned frame leaves the
next unread source field intact, even when the two intervals overlap. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {b : Bank} {i m n u v : ℕ}

def spread (m u v : ℕ) (b : Bank) : ℕ → ℕ → Bank × ℕ
  | 0, _ => (b,0)
  | n+1, i =>
    let t := spread m u v b n (i+1)
    let f := rewriteCell m u v t.1 i
    (f.1,t.2+f.2)

theorem spread_spec (hu : u ≤ v) (hs : (i+n)*v ≤ b.size) (m : ℕ) :
    let t := spread m u v b n i
    Window (i*v) ((i+n)*v) b t.1 ∧
      (∀ j, i ≤ j → j < i+n → (load v (j*v) t.1).val = lengthAt m u b j) ∧
      t.2 = min n (m-i)*u+n*v := by
  induction n generalizing i with
  | zero =>
    rw [spread,min_eq_left (Nat.zero_le _),Nat.zero_mul,Nat.zero_mul]
    exact ⟨Window.refl _ _ _,fun _ h h' => (not_lt.mpr h h').elim,rfl⟩
  | succ n ih =>
    have ha : i+(n+1) = i+1+n := by omega
    rw [ha] at hs
    obtain ⟨e,r,hp⟩ := ih (i := i+1) hs
    have hl : i*v+v ≤ (i+1+n)*v := cell_end v (by omega)
    have hb := (hl.trans hs).trans_eq e.size.symm
    obtain ⟨f,hx,hq⟩ := cell_spec hu hb m
    have he : i*u+u ≤ (i+1)*v := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_left _ hu
    rw [lengthAt_keep e he] at hx
    simp only [spread,ha,hp,hq]
    refine ⟨(e.widen (Nat.mul_le_mul_right _ (Nat.le_succ i)) le_rfl).trans
      (f.widen le_rfl hl),?_,?_⟩
    · intro j hj ht
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact hx
      · rw [f.read (Or.inr (cell_end v h))]
        exact r j h ht
    · by_cases hi : i < m
      · rw [ite_eq_left hi,show min (n+1) (m-i) = min n (m-(i+1))+1 by omega,
          Nat.succ_mul,Nat.succ_mul]
        omega
      · rw [ite_eq_right hi,show min (n+1) (m-i) = min n (m-(i+1)) by omega,Nat.succ_mul]
        omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
