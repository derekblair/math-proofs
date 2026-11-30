
namespace AgrawalIV1
open Real

theorem selfMode_symm (k l : ℕ) : selfMode k l = selfMode l k := by
  unfold selfMode
  rw [Nat.add_comm l k]
  have h : (k+l).choose l = (k+l).choose k :=
    Nat.choose_symm_of_eq_add (show k+l=l+k by omega)
  rw [h]
  ring

theorem selfMode_move_towards_center {k l : ℕ} (hkl : k ≤ l) :
    selfMode (k+1) l ≤ selfMode k (l+1) := by
  by_cases hk : k=0
  · subst k
    rw [selfMode_symm 0, selfMode_zero]
    simpa [selfModeCap] using (selfModeCap_le_one (0+1+l) 1)
  have hl : 0 < l := (Nat.pos_of_ne_zero hk).trans_le hkl
  let n := k+1+l
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by dsimp [n]; omega)
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hlR : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hk₁ : 0 < (k:ℝ)+1 := by positivity
  have hl₁ : 0 < (l:ℝ)+1 := by positivity
  have he : k+(l+1)=n := by dsimp [n]; omega
  have hchoose : (n.choose (k+1):ℝ)*((k:ℝ)+1) =
      (n.choose k:ℝ)*((l:ℝ)+1) := by
    have h := Nat.choose_succ_right_eq n k
    rw [show n-k=l+1 by dsimp [n]; omega] at h
    exact_mod_cast h
  have hphi (r : ℝ) (hr : r≠0) : 1+1/r=(r+1)/r := by field_simp
  have hprod : selfMode (k+1) l * ((1+1/(l:ℝ))^l) =
      selfMode k (l+1) * ((1+1/(k:ℝ))^k) := by
    unfold selfMode
    change (n.choose (k+1):ℝ)*(((↑(k+1:ℕ):ℝ))/(n:ℝ))^(k+1)*
          ((l:ℝ)/(n:ℝ))^l * _ =
      ((k+(l+1)).choose k:ℝ)*((k:ℝ)/((↑(k+(l+1):ℕ)):ℝ))^k*
          (((↑(l+1:ℕ):ℝ))/((↑(k+(l+1):ℕ)):ℝ))^(l+1)*_
    rw [he, hphi _ hlR, hphi _ hkR]
    simp only [Nat.cast_add, Nat.cast_one, div_pow, pow_succ]
    have hv : (n.choose (k+1):ℝ) = (n.choose k:ℝ)*((l:ℝ)+1)/((k:ℝ)+1) :=
      (eq_div_iff hk₁.ne').2 hchoose
    rw [hv]
    field_simp [hn,hkR,hlR,hk₁.ne',hl₁.ne']
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : 0<(1+1/(l:ℝ))) l)
  rw [hprod]
  exact mul_le_mul_of_nonneg_left (growth_mono (Nat.pos_of_ne_zero hk) hkl) (selfMode_nonneg _ _)

theorem selfMode_fixed_size_left {n i k : ℕ} (hi : i≤k) (hk : 2*k≤n) :
    selfMode k (n-k) ≤ selfMode i (n-i) := by
  induction k, hi using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hj : 2*j≤n := by omega
    have he : n-j=(n-(j+1))+1 := by omega
    apply le_trans _ (ih hj)
    rw [he]
    exact selfMode_move_towards_center (by omega)

theorem selfModeCap_block {L i k v : ℕ} (hi : i≤k) (hk : k<v) :
    selfModeCap L k ≤ max (selfModeCap L i) (selfModeCap L (v-1)) := by
  by_cases hv : v-1 ≤ L
  · have hj : v-1≥k := by omega
    have hki : k≤L := hj.trans hv
    simp only [selfModeCap, if_pos (hi.trans hki), if_pos hki, if_pos hv]
    by_cases hm : 2*k≤L
    · exact (selfMode_fixed_size_left hi hm).trans (le_max_left _ _)
    · rw [selfMode_symm k, selfMode_symm (v-1)]
      have h₁ : L-(v-1) ≤ L-k := by omega
      have h₂ : 2*(L-k) ≤ L := by omega
      have h := selfMode_fixed_size_left h₁ h₂
      rw [show L-(L-k)=k by omega, show L-(L-(v-1))=v-1 by omega] at h
      exact h.trans (le_max_right _ _)
  · have he : selfModeCap L (v-1)=1 := if_neg hv
    exact (selfModeCap_le_one L k).trans (he ▸ le_max_right _ _)

#print axioms selfModeCap_block
end AgrawalIV1
