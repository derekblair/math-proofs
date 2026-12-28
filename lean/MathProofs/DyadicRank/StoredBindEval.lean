import MathProofs.DyadicRank.StoredBindBody

/-! A main expression leaves the input view intact. In particular,
a second occurrence of an auxiliary need only read its saved cell. -/
namespace DyadicRank.StoredBind
open Tape Tape.Formula
variable {n k : ℕ} {I R : Type} [DecidableEq I] [CommRing R]

theorem body_run (v : I ⊕ Aux n → R) (g : Formula (I ⊕ Aux n))
    (s : ℕ) (hs : 2*n+1 ≤ s) (hk : s + g.peak ≤ k)
    (x : File I k → R) (hx : ∀ i, x (source n k i) = v i) :
    ∃ y : File I k → R,
      (∀ t, run (body k g s t) x = run t y) ∧
      (∀ i, y (source n k i) = v i) ∧
      (∀ j < s, y (slot I k j) = x (slot I k j)) ∧
      y (slot I k s) = value v g := by
  induction g generalizing s x with
  | lit z =>
    have h : s ≤ k := by omega
    refine ⟨Function.update x (slot I k s) (z : R),fun _ => rfl,?_,?_,?_⟩
    · intro i
      rw [Function.update_of_ne (separated i hs h),hx]
    · intro j hj
      rw [Function.update_of_ne (slot_ne I hj h)]
    · rw [Function.update_self,value]
  | leaf i =>
    have h : s ≤ k := by omega
    let j := slot I k s
    let y := Function.update x j 1
    refine ⟨Function.update y j (y j * y (source n k i)),?_,?_,?_,?_⟩
    · intro t
      simp only [body,run,eval,Int.cast_one,y,j]
    · intro a
      simp only [y,j,Function.update_of_ne (separated a hs h),hx]
    · intro l hl
      simp only [y,j,Function.update_of_ne (slot_ne I hl h)]
    · simp only [y,j,Function.update_self,Function.update_of_ne (separated i hs h),
        one_mul,hx,value]
  | node m a b ia ib =>
    rw [peak] at hk
    have h : s ≤ k := by omega
    obtain ⟨y,ha,hy,hu,va⟩ := ia s hs (by omega) x hx
    obtain ⟨z,hb,hz,hl,vb⟩ := ib (s+1) (by omega) (by omega) y hy
    let j := slot I k s
    let l := slot I k (s+1)
    let t := if m then Gate.mul j l else Gate.add j l
    refine ⟨Function.update z j (eval t z),?_,?_,?_,?_⟩
    · intro c
      rw [body,ha,hb,run]
    · intro i
      rw [Function.update_of_ne (separated i hs h),hz]
    · intro i hi
      rw [Function.update_of_ne (slot_ne I hi h),hl i (by omega)]
      exact hu i hi
    · have he := (hl s (Nat.lt_succ_self s)).trans va
      rw [Function.update_self]
      cases m
      · exact congrArg₂ (· + ·) he vb
      · exact congrArg₂ (· * ·) he vb

end DyadicRank.StoredBind
