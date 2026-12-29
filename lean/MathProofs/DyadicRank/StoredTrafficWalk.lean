import MathProofs.DyadicRank.StoredTrafficPass

/-! The read for step j sees exactly the word at the start of the
pass. After the write no later step changes this result. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word)
open Batch (bits lt_two_pow)
open MomentPacked (view edit_spec)
open MomentPacked.Cursor (get_eq set_eq)
open StoredBatch.Packed (port)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {l s k : ℕ} {a : Bank}

set_option maxHeartbeats 1200000 in
theorem walk_spec (f : Action s k) (ha : l+s*k ≤ a.size) (j : ℕ) (hj : j ≤ s) :
    let u := walk l f a j
    let v := view l s k a
    Window l (l+s*k) a u.1 ∧
      (∀ i : Fin s, view l s k u.1 i = if i.val < j then (f i (v i)).1 else v i) ∧
      u.2 = j*stride l s k + subtotal (fun i => (f i (v i)).2) j := by
  induction j with
  | zero =>
    refine ⟨Window.refl _ _ _,fun i => ?_,?_⟩ <;> simp [walk,subtotal]
  | succ j ih =>
    let r : Fin s := ⟨j,hj⟩
    obtain ⟨hw,hv,hc⟩ := ih (Nat.le_of_lt hj)
    have he : view l s k (walk l f a j).1 r = view l s k a r :=
      (hv r).trans (ite_eq_right (Nat.lt_irrefl j))
    have hr : j < s := hj
    obtain ⟨hw',hv'⟩ := edit_spec r (f r (view l s k a r)).1 (ha.trans_eq hw.size.symm)
    have ha' := lt_two_pow (l+s*k)
    have hr' : view l s k (walk l f a j).1 ⟨j,hr⟩ = view l s k a ⟨j,hr⟩ := he
    simp only [walk,dite_eq_left hr,get_eq _ _ ha',hr',set_eq _ _ _ ha']
    refine ⟨hw.trans hw',fun i => ?_,?_⟩
    · rw [hv']
      by_cases h : i = r
      · subst i
        rw [Function.update_self,ite_eq_left (Nat.lt_succ_self j)]
      · have hn : i.val ≠ j := fun h' => h (Fin.ext h')
        rw [Function.update_of_ne h,hv]
        exact if_congr (by omega) rfl rfl
    · rw [hc,subtotal_next _ r]
      dsimp only [MomentStream.price,stride,port,r]
      ring

theorem full (f : Action s k) (ha : l+s*k ≤ a.size) :
    let u := walk l f a s
    let v := view l s k a
    Window l (l+s*k) a u.1 ∧
      (∀ i, view l s k u.1 i = (f i (v i)).1) ∧
      u.2 = s*stride l s k + ∑ i, (f i (v i)).2 := by
  obtain ⟨hw,hv,hc⟩ := walk_spec f ha s le_rfl
  rw [subtotal_full] at hc
  exact ⟨hw,fun i => (hv i).trans (ite_eq_left i.isLt),hc⟩

end DyadicRank.StoredTraffic
