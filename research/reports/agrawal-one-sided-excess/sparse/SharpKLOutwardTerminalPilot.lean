import SharpKLOutwardTerminal
import SharpKLOutwardFirstGrid

namespace SharpKL
open Real Set SharpKL.Cover

def outwardIndexedOK (P₀ P₁ T₀ T₁ N K : ℕ) : Prop :=
    1000*outwardTerminalNumer P₀ P₁ 64 (16384*T₀) (16384*T₁) N K <
      735*N*capScale18^4

theorem outwardIndexedOK_sound {P₀ P₁ T₀ T₁ N K n : ℕ} {p a : ℝ}
    (hP₀ : P₀<64) (hP₁ : P₁<64) (hN : 0<N) (hK₀ : 0<K) (hK : K≤N)
    (hSize : 64*N^2≤2^129)
    (hn : 0<n) (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (hB : 512≤(n:ℝ)*p)
    (hP : p∈Icc ((P₀:ℝ)/64) ((P₁:ℝ)/64))
    (hT : a*((n:ℝ)*p)∈Icc ((T₀:ℝ)/8) ((T₁:ℝ)/8))
    (ok : outwardIndexedOK P₀ P₁ T₀ T₁ N K) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  have hEq (T : ℕ) : (((16384*T:ℕ):ℝ)/(tiltScale17:ℝ))=(T:ℝ)/8 := by
    push_cast
    norm_num [tiltScale17]
    ring
  have hT' : a*(n:ℝ)*p∈Icc (((16384*T₀:ℕ):ℝ)/(tiltScale17:ℝ))
      (((16384*T₁:ℕ):ℝ)/(tiltScale17:ℝ)) := by
    rw [hEq,hEq,mul_assoc]
    exact hT
  have hs := outwardTerminalNumer_sound hP₀ hP₁ hN hK₀ hK hSize
    (by decide : 64≤2^129) hn hp hp' ha hB (by exact_mod_cast hP) hT'
  apply hs.trans
  have hnPos : (0:ℝ)<N := by exact_mod_cast hN
  have hReal : (1000:ℝ)*(outwardTerminalNumer P₀ P₁ 64 (16384*T₀) (16384*T₁) N K:ℝ) <
      735*(N:ℝ)*(capScale18:ℝ)^4 := by unfold outwardIndexedOK at ok; exact_mod_cast ok
  have hL : (outwardTerminalNumer P₀ P₁ 64 (16384*T₀) (16384*T₁) N K:ℝ)/
      ((N:ℝ)*(capScale18:ℝ)^4)≤735/1000 := by
    have hS : (0:ℝ)<capScale18 := by norm_num [capScale18]
    apply (div_le_iff₀ (mul_pos hnPos (pow_pos hS _))).2
    linarith only [hReal]
  apply hL.trans
  apply (le_div_iff₀ (exp_pos _)).2
  linarith only [Real.exp_one_lt_d9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardPilot1 : outwardIndexedOK 0 16 12 15 32 16 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardPilot2 : outwardIndexedOK 16 24 12 15 32 12 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardPilot3 : outwardIndexedOK 24 32 12 13 32 8 := by
  unfold outwardIndexedOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem outwardPilot4 : outwardIndexedOK 24 32 13 15 32 8 := by
  unfold outwardIndexedOK
  decide +kernel

theorem outward_tau_fifteen_eighths_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a)
    (hB : 512≤(n:ℝ)*p) (hT : a*((n:ℝ)*p)≤15/8) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  by_cases h0 : a*((n:ℝ)*p)≤3/2
  · exact outward_tau_three_halves_sharp hn hp hp' ha hB h0
  have hL : 3/2≤a*((n:ℝ)*p) := le_of_not_ge h0
  by_cases h1 : p≤1/4
  · apply outwardIndexedOK_sound (P₀:=0) (P₁:=16) (T₀:=12) (T₁:=15) (N:=32) (K:=16)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hp hp' ha hB
    · norm_num; exact ⟨hp.le,h1⟩
    · norm_num; exact ⟨hL,hT⟩
    · exact outwardPilot1
  by_cases h2 : p≤3/8
  · apply outwardIndexedOK_sound (P₀:=16) (P₁:=24) (T₀:=12) (T₁:=15) (N:=32) (K:=12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hp hp' ha hB
    · norm_num; exact ⟨le_of_not_ge h1,h2⟩
    · norm_num; exact ⟨hL,hT⟩
    · exact outwardPilot2
  by_cases h3 : a*((n:ℝ)*p)≤13/8
  · apply outwardIndexedOK_sound (P₀:=24) (P₁:=32) (T₀:=12) (T₁:=13) (N:=32) (K:=8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hp hp' ha hB
    · norm_num; exact ⟨le_of_not_ge h2,hp'⟩
    · norm_num; exact ⟨hL,h3⟩
    · exact outwardPilot3
  · apply outwardIndexedOK_sound (P₀:=24) (P₁:=32) (T₀:=13) (T₁:=15) (N:=32) (K:=8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hp hp' ha hB
    · norm_num; exact ⟨le_of_not_ge h2,hp'⟩
    · norm_num; exact ⟨le_of_not_ge h3,hT⟩
    · exact outwardPilot4

#print axioms outwardIndexedOK_sound
#print axioms outward_tau_fifteen_eighths_sharp
end SharpKL
