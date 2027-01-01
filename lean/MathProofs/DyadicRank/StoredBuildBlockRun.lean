import MathProofs.DyadicRank.StoredBuildBlockEmit

/-! A run returning in slot s preserves all sites and all lower
scratch slots. This also applies when its inputs contain tangents. -/
namespace DyadicRank.StoredBuild.Block
open Tape (run run_append)
open Tape.Formula (File slot slot_ne)
open StoredBind (mass)
variable {I R : Type} [DecidableEq I] [CommRing R] {k : ℕ}

theorem emit_run (v : I → R) (a : Block I) (s : ℕ) (hs : s+a.cost ≤ k+1)
    (x : File I k → R) (hx : ∀ i, x (.inl i) = v i) :
    ∃ y : File I k → R,
      (∀ t, run (emitTo k a s t) x = run t y) ∧
      (∀ i, y (.inl i) = v i) ∧
      (∀ j < s, y (slot I k j) = x (slot I k j)) ∧
      y (slot I k s) = eval v a := by
  induction a generalizing s x with
  | zero =>
    rw [cost] at hs
    refine ⟨Function.update x (slot I k s) 0,?_,?_,?_,?_⟩
    · intro t
      simp only [emitTo,run,Tape.eval,Int.cast_zero]
    · intro i
      rw [Function.update_of_ne (show Sum.inl i ≠ slot I k s by simp [slot]),hx]
    · intro j hj
      rw [Function.update_of_ne (slot_ne I hj (by omega : s ≤ k))]
    · rw [Function.update_self,eval]
  | atom f g =>
    rw [cost] at hs
    let u := g.size + mass f
    have hu : s+u ≤ k := by unfold u; omega
    let e : File I u → File I k := shift k s
    have hi : Function.Injective e := shift_injective hu
    obtain ⟨he,hy⟩ := local_run f g (x ∘ e)
    refine ⟨run (move e (localCode f g)) x,?_,?_,?_,?_⟩
    · intro t
      rw [emitTo,run_append]
    · intro i
      exact (run_move hi (localCode f g) x (.inl i)).trans ((hy i).trans (hx i))
    · intro j hj
      exact outside e (localCode f g) x _ (shift_avoids hu hj)
    · have hv : (fun i => (x ∘ e) (.inl i)) = v := funext hx
      rw [hv] at he
      rw [← shift_first I u k s]
      exact (run_move hi (localCode f g) x (slot I u 0)).trans he
  | add a b ia ib =>
    rw [cost] at hs
    obtain ⟨y,ha,hy,hl,va⟩ := ia s (by omega) x hx
    obtain ⟨z,hb,hz,hr,vb⟩ := ib (s+1) (by omega) y hy
    let i := slot I k s
    let j := slot I k (s+1)
    refine ⟨Function.update z i (z i + z j),?_,?_,?_,?_⟩
    · intro t
      simp only [emitTo,ha,hb,run,Tape.eval,i,j]
    · intro l
      rw [Function.update_of_ne (show Sum.inl l ≠ i by simp [i,slot]),hz]
    · intro l h
      rw [Function.update_of_ne (slot_ne I h (by omega : s ≤ k)),hr l (by omega),hl l h]
    · rw [Function.update_self]
      exact congrArg₂ (· + ·) ((hr s (Nat.lt_succ_self s)).trans va) vb
  | neg a ih =>
    rw [cost] at hs
    obtain ⟨y,ha,hy,hl,va⟩ := ih s (by omega) x hx
    let i := slot I k s
    let j := slot I k (s+1)
    let z := Function.update y j (-1)
    have h : s+1 ≤ k := by omega
    refine ⟨Function.update z i (z i * z j),?_,?_,?_,?_⟩
    · intro t
      rw [emitTo,ha]
      simp only [run,Tape.eval,Int.cast_neg,Int.cast_one,z,i,j]
    · intro l
      simp only [z,Function.update_of_ne (show Sum.inl l ≠ i by simp [i,slot]),
        Function.update_of_ne (show Sum.inl l ≠ j by simp [j,slot]),hy]
    · intro l hls
      simp only [z,i,j,Function.update_of_ne (slot_ne I hls (by omega : s ≤ k)),
        Function.update_of_ne (slot_ne I (show l < s+1 by omega) h),hl l hls]
    · simp only [z,i,j,Function.update_self,Function.update_of_ne (slot_ne I (Nat.lt_succ_self s) h),
        va,mul_neg_one,eval]

end DyadicRank.StoredBuild.Block
