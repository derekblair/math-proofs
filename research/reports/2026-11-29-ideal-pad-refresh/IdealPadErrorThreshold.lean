import Mathlib

namespace IdealPadErrorThreshold

variable {I A : Type*} [Fintype I] [DecidableEq A]

theorem intersect_balls {x y : I → A} {e : ℕ} (h : hammingDist x y ≤ 2*e) :
    ∃ w : I → A, hammingDist x w ≤ e ∧ hammingDist y w ≤ e := by
  classical
  let D := Finset.univ.filter fun i : I => x i ≠ y i
  have hD : D.card = hammingDist x y := rfl
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq
    (min_le_right e D.card)
  let w := fun i => if i ∈ S then y i else x i
  have hx : (Finset.univ.filter fun i => x i ≠ w i) = S := by
    ext i
    by_cases hs : i ∈ S
    · have hd : x i ≠ y i := (Finset.mem_filter.mp (hS hs)).2
      simp [w,hs,hd]
    · simp [w,hs]
  have hy : (Finset.univ.filter fun i => y i ≠ w i) = D \ S := by
    ext i
    by_cases hs : i ∈ S
    · simp [w,hs]
    · simp [w,hs,D,ne_comm]
  refine ⟨w, ?_, ?_⟩
  · show (Finset.univ.filter fun i => x i ≠ w i).card ≤ e
    rw [hx,hcard]
    exact min_le_left _ _
  · show (Finset.univ.filter fun i => y i ≠ w i).card ≤ e
    rw [hy,Finset.card_sdiff_of_subset hS,hcard]
    have hh : D.card ≤ 2*e := hD.trans_le h
    omega

theorem unique_decoder_distance {K : Type*} (decode : (I → A) → K)
    (x y : I → A) (kx ky : K) (hne : kx ≠ ky) (e : ℕ)
    (correctX : ∀ w, hammingDist x w ≤ e → decode w = kx)
    (correctY : ∀ w, hammingDist y w ≤ e → decode w = ky) :
    2*e < hammingDist x y := by
  by_contra! h
  obtain ⟨w, hx, hy⟩ := intersect_balls h
  exact hne ((correctX w hx).symm.trans (correctY w hy))

#print axioms intersect_balls
#print axioms unique_decoder_distance
end IdealPadErrorThreshold
