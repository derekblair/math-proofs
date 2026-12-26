import OddJ
open Finset
namespace ThreeColLower

def maskEval (B : Finset ℕ) (x : ℝ) : ℝ := ∑ b∈B,x^b

theorem odd_span_tile_even_card (A B : Finset ℕ) (d N : ℕ)
    (hN : 0<N) (hd : Odd d) (h0 : 0∈B) (hdB : d∈B) (hbound : ∀ b∈B,b≤d)
    (hi : Set.InjOn (fun p : ℕ×ℕ => p.1+p.2) ↑(A ×ˢ B))
    (htile : (A ×ˢ B).image (fun p : ℕ×ℕ => p.1+p.2)=range N) :
    Even B.card := by
  have hpos0 : maskEval B 0=1 := by
    unfold maskEval
    rw [sum_eq_single 0]
    · simp
    · intro b hb hn
      exact zero_pow hn
    · exact fun h => False.elim (h h0)
  have hneg : maskEval B (-2)<0 := by
    have hsub : B.erase d⊆range d := by
      intro b hb
      apply mem_range.mpr
      have h := hbound b (mem_of_mem_erase hb)
      have hn := ne_of_mem_erase hb
      omega
    have hle : (∑ b∈B.erase d,(-2:ℝ)^b)≤∑ b∈range d,(2:ℝ)^b := by
      calc
        _≤∑ b∈B.erase d,(2:ℝ)^b := by
          apply sum_le_sum
          intro b _
          have h := le_abs_self ((-2:ℝ)^b)
          simpa [abs_pow] using h
        _≤_ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    have hg := geom_sum_mul (2:ℝ) d
    norm_num at hg
    have hpow : (-2:ℝ)^d=-(2:ℝ)^d := by
      rw [show (-2:ℝ)=(-1)*2 by norm_num,mul_pow,hd.neg_one_pow]
      ring
    have hs : (∑ b∈B.erase d,(-2:ℝ)^b)+(-2:ℝ)^d=maskEval B (-2) := sum_erase_add _ _ hdB
    rw [hpow] at hs
    linarith
  have hcont : Continuous (maskEval B) := by unfold maskEval; fun_prop
  have hz : (0:ℝ)∈Set.Icc (maskEval B (-2)) (maskEval B 0) := ⟨hneg.le,by rw [hpos0]; norm_num⟩
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Icc (show (-2:ℝ)≤0 by norm_num) hcont.continuousOn hz
  have he : (∑ i∈range N,r^i)=0 := by
    calc
      _ = ∑ i∈(A ×ˢ B).image (fun p : ℕ×ℕ => p.1+p.2),r^i := by rw [htile]
      _ = ∑ p∈A ×ˢ B, r^(p.1+p.2) := sum_image hi
      _ = maskEval A r*maskEval B r := by
        rw [sum_product A B (fun p : ℕ×ℕ => r^(p.1+p.2))]; simp_rw [pow_add,←mul_sum]; unfold maskEval; rw [sum_mul]
      _ = 0 := by rw [hroot,mul_zero]
  have hp := geom_sum_mul r N
  rw [he,zero_mul] at hp
  have hp' : r^N=1 := by linarith
  have hab : |r|^N=1 := by rw [←abs_pow,hp',abs_one]
  have hab' := (pow_eq_one_iff_of_nonneg (abs_nonneg r) hN.ne').mp hab
  rw [abs_of_nonpos hr.2] at hab'
  have hr' : r=-1 := by linarith
  rw [hr'] at hroot
  have heq (b : ℕ) : (-1:ℝ)^b=2*(if Even b then 1 else 0)-1 := by
    by_cases h : Even b
    · rw [h.neg_one_pow]; norm_num [h]
    · have ho : Odd b := by rw [Nat.even_iff] at h; rw [Nat.odd_iff]; omega
      rw [ho.neg_one_pow]; norm_num [h]
  let E := B.filter (fun b => Even b)
  have hsum : (∑ b∈B, if Even b then (1:ℝ) else 0)=(E.card:ℝ) := by
    rw [←sum_filter (fun b=>Even b) (fun _ : ℕ => (1:ℝ))]
    simp [E]
  have hs : maskEval B (-1)=2*(E.card:ℝ)-(B.card:ℝ) := by
    unfold maskEval
    simp_rw [heq,sum_sub_distrib,←mul_sum,hsum]
    simp
  rw [hroot] at hs
  have hc : (B.card:ℝ)=2*(E.card:ℝ) := by linarith
  have hcn : B.card=2*E.card := by exact_mod_cast hc
  exact ⟨E.card,by omega⟩

theorem no_odd_J_counting_equality (J q : ℕ) (hJ : 3≤J) (hodd : Odd J)
    (hq : 0<q) (A : Finset ℕ) (hcard : A.card=J*q)
    (hbound : ∀ a∈A,a≤J*J*(q-1)+1) : ¬ PhiFree q A := by
  intro hf
  obtain ⟨B,hB,hb,h0,hmax,hi,ht⟩ := generalized_last_tile J q hJ hq A hcard hbound hf
  have hT : 9≤J*J := Nat.mul_le_mul hJ hJ
  have hodd2 : Odd (J*J-2) := by
    have ho := hodd.mul hodd
    rw [Nat.odd_iff] at ho ⊢
    omega
  have he := odd_span_tile_even_card A B (J*J-2) (J*J*q)
    (by positivity) hodd2 h0 hmax hb hi ht
  rw [hB] at he
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at hodd
  omega
end ThreeColLower
#print axioms ThreeColLower.odd_span_tile_even_card
#print axioms ThreeColLower.no_odd_J_counting_equality
