import Mathproofs.MatrixExponent.Acceptance

namespace Mathproofs.MatrixExponent.Network

open Batcher

noncomputable def checkerAt {R : Type*} [CommSemiring R] (n : ℕ) :
    (m : ℕ) → 0 < m → Network R (MidWire m n)
  | 0,h => False.elim (Nat.not_lt_zero _ h)
  | t+1,_ => checker t n

open Classical in
theorem eval_checkerAt {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 0 < m) (a : LayerBits m n) :
    (checkerAt (R := R) n m hm).eval (fun x => a x.1 x.2) =
      if AdjacentStrict (fun j => WordComparator.value n (a j)) then 1 else 0 := by
  cases m with
  | zero => omega
  | succ t =>
    rw [checkerAt, eval_checker]
    by_cases h : AdjacentStrict (fun j => WordComparator.value n (a j))
    · simp only [h, ite_true]
      apply Finset.prod_eq_one
      intro e _
      have he := h e.val (by omega : e.val + 1 < t + 1)
      exact ite_eq_left he
    · simp only [h, ite_false]
      have e : ∃ (j : ℕ) (hj : j+1 < t+1), ¬
          WordComparator.value n (a ⟨j, by omega⟩) <
          WordComparator.value n (a ⟨j+1,hj⟩) := by
        by_contra! hn
        exact h hn
      obtain ⟨j,hj,hbad⟩ := e
      let j' : Fin t := ⟨j,by omega⟩
      apply Finset.prod_eq_zero (Finset.mem_univ j')
      exact ite_eq_right hbad

theorem volume_checkerAt {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 0 < m) (hn : 1 ≤ n) :
    (checkerAt (R := R) n m hm).volume ≤ 27*m*n := by
  cases m with
  | zero => omega
  | succ t =>
    rw [checkerAt, volume_checker]
    nlinarith only [Nat.le_mul_of_pos_right t (by omega : 0 < n),
      Nat.le_mul_of_pos_left n (Nat.succ_pos t)]

/-- The finite-slot network for the exact distinct-word predicate of §2.1. -/
noncomputable def distinctNetwork {R : Type*} [CommSemiring R] (w : ℕ) :
    Network R (MidWire (2^w) (2*w)) :=
  terminal (levelNetwork (sortingLevels w true))
    (checkerAt (2*w) (2^w) (by positivity))

open Classical in
theorem eval_distinctNetwork {R : Type*} [CommSemiring R] (w : ℕ)
    (x : LayerBits (2^w) (2*w)) :
    (distinctNetwork (R := R) w).eval (fun j => x j.1 j.2) =
      if Function.Injective x then 1 else 0 := by
  unfold distinctNetwork
  rw [eval_terminal_deterministic _ _ (runLevelBits (sortingLevels w true))
      (eval_levelNetwork (sortingLevels w true)), eval_checkerAt]
  rw [show AdjacentStrict (fun j =>
      WordComparator.value (2*w) (runLevelBits (sortingLevels w true) x j)) =
      Function.Injective x from propext (wiredSorting_adjacent_iff x)]
  by_cases hx : Function.Injective x <;> simp [hx]

theorem volume_distinctNetwork {R : Type*} [CommSemiring R] {w : ℕ}
    (hw : 1 ≤ w) :
    (distinctNetwork (R := R) w).volume ≤ 93*(2*w*2^w)*w^2 := by
  let m : ℕ := 2^w
  let n : ℕ := 2*w
  let L := sortingLevels w true
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hV := volume_terminal (levelNetwork (R := R) (n := n) L)
    (checkerAt n m hm)
  have hG := volume_levelNetwork (R := R) (n := n) L hn
  have hP := volume_checkerAt (R := R) hm hn
  have hfirst : (distinctNetwork (R := R) w).volume ≤ (L.length + 2)*(31*m*n) := by
    change (distinctNetwork (R := R) w).volume + m*n = _ at hV
    change (levelNetwork (R := R) (n := n) L).volume ≤
      (L.length+1)*(31*m*n) at hG
    calc
      _ ≤ (distinctNetwork (R := R) w).volume + m*n := Nat.le_add_right _ _
      _ = _ := hV
      _ ≤ (L.length+1)*(31*m*n) + 27*m*n := Nat.add_le_add hG hP
      _ ≤ (L.length+2)*(31*m*n) := by
        rw [show (L.length+2)*(31*m*n) =
          (L.length+1)*(31*m*n) + 31*(m*n) by ring]
        exact Nat.add_le_add_left
          (by simpa only [Nat.mul_assoc] using
            (Nat.mul_le_mul_right (m*n) (by decide : 27 ≤ 31))) _
  have depth : 2*L.length = w*(w+1) := by
    dsimp [L]
    rw [sortingLevels_length, sortLayers_depth]
  have hs : w ≤ w^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hd : L.length + 2 ≤ 3*w^2 := by nlinarith only [depth,hs,hw]
  calc
    _ ≤ (L.length + 2)*(31*m*n) := hfirst
    _ ≤ (3*w^2)*(31*m*n) := Nat.mul_le_mul_right _ hd
    _ = 93*(2*w*2^w)*w^2 := by dsimp [m,n]; ring

open Classical in
/-- Uniform Part 1 upper bound, over every commutative coefficient semiring. -/
theorem distinctNetwork_upperBound {R : Type*} [CommSemiring R] :
    ∃ C : ℕ, ∀ w : ℕ, 1 ≤ w →
      ∃ G : Network.{_,0,0,0} R (MidWire (2^w) (2*w)),
        (∀ x : LayerBits (2^w) (2*w),
          G.eval (fun j => x j.1 j.2) = if Function.Injective x then 1 else 0) ∧
        G.volume ≤ C*(2*w*2^w)*w^2 := by
  classical
  exact ⟨93, fun w hw => ⟨distinctNetwork w, eval_distinctNetwork (R := R) w, volume_distinctNetwork (R := R) hw⟩⟩

end Mathproofs.MatrixExponent.Network

#print axioms Mathproofs.MatrixExponent.Network.eval_checkerAt
#print axioms Mathproofs.MatrixExponent.Network.volume_checkerAt
#print axioms Mathproofs.MatrixExponent.Network.eval_distinctNetwork
#print axioms Mathproofs.MatrixExponent.Network.volume_distinctNetwork
#print axioms Mathproofs.MatrixExponent.Network.distinctNetwork_upperBound
