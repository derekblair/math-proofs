namespace AgrawalIV1
open Real BigOperators

theorem signedPoissonAdaptiveBoxBounds {R D x y r s K B : ℕ} {q : ℝ}
    {prepared : List PreparedSignedRow}
    (hx : 0 < x) (hy : x ≤ y) (h₀ : (x:ℝ)/1024 ≤ q) (h₁ : q ≤ (y:ℝ)/1024)
    (hs : 0 < s) (hr : r ≤ s) (h8 : s ≤ 8*(s-r))
    (hRaw : prepared = (signedAdaptiveRows R D x y K poissonModeFastGrid (K+1) 0).map
      (signedPrepareRow x y))
    (hB : (signedPreparedTotalFast r s prepared).1 ≤ B ∧ (signedPreparedTotalFast r s prepared).2 ≤ B) :
    (∑ k ∈ Finset.Ico 0 (K+1),poissonSignedLeft q ((r:ℝ)/(s:ℝ)) k) ≤ (B:ℝ)/signedScale ∧
    (∑ k ∈ Finset.Ico 0 (K+1),poissonSignedRight q ((r:ℝ)/(s:ℝ)) k) ≤ (B:ℝ)/signedScale := by
  have hp := signedAdaptiveRows_partition R D x y K poissonModeFastGrid (K+1) 0 (by omega) (by omega)
  have hm : ∀ a ∈ signedAdaptiveRows R D x y K poissonModeFastGrid (K+1) 0,
      poissonMode a.1 ≤ (a.2.2:ℝ)/(signedScale:ℝ) := by
    intro a ha
    rw [signedAdaptiveRows_modes R D x y K poissonModeFastGrid (K+1) 0 a ha]
    exact poissonModeFastGrid_sound _
  rw [signedPreparedTotalFast_eq,hRaw,signedPreparedTotal_eq] at hB
  have T := signedCachedRectangleSum_bounds hx hy h₀ h₁ hs hr h8 hp hm
  exact ⟨T.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hB.1) (by positivity)),
    T.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hB.2) (by positivity))⟩

theorem adReplayRates_eq : adReplayRates = reducedFirstRates := by rfl
def adReplayTicks : List (ℕ×ℕ) := [(16,32),(32,48),(48,81),(81,147),(147,278),(278,409),(409,541),(541,672),(672,803),(803,934),(934,1066),(1066,1197),(1197,1328),(1328,1459),(1459,1591),(1591,1722)]
theorem adReplayTicks_partition : signedTickCover 16 1722 adReplayTicks := by decide +kernel
theorem signedPoissonAdaptiveFirst16 {q : ℝ} (h₀ : (16:ℝ)/1024 ≤ q) (h₁ : q ≤ (1722:ℝ)/1024)
    {t : ℕ×ℕ×ℕ} (ht : t ∈ adReplayRates) :
    (∑ k ∈ Finset.Ico 0 32769,poissonSignedLeft q ((t.1:ℝ)/t.2.1) k)
      ≤ (t.2.2:ℝ)/signedScale ∧
    (∑ k ∈ Finset.Ico 0 32769,poissonSignedRight q ((t.1:ℝ)/t.2.1) k)
      ≤ (t.2.2:ℝ)/signedScale := by
  have ht' : t ∈ reducedFirstRates := by simpa only [adReplayRates_eq] using ht
  obtain ⟨hs,hr,h8⟩ := reducedFirstRateGeometry t ht'
  obtain ⟨I,hI,hL,hR⟩ := signedTickCover_exists (by decide) adReplayTicks_partition h₀ h₁
  simp only [adReplayTicks,List.mem_cons,List.not_mem_nil,or_false] at hI
  rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox0_raw (adReplayBox0_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox1_raw (adReplayBox1_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox2_raw (adReplayBox2_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox3_raw (adReplayBox3_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox4_raw (adReplayBox4_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox5_raw (adReplayBox5_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox6_raw (adReplayBox6_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox7_raw (adReplayBox7_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox8_raw (adReplayBox8_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox9_raw (adReplayBox9_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox10_raw (adReplayBox10_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox11_raw (adReplayBox11_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox12_raw (adReplayBox12_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox13_raw (adReplayBox13_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox14_raw (adReplayBox14_checked t ht)
  · exact signedPoissonAdaptiveBoxBounds (by decide) (by decide) hL hR hs hr h8 adReplayBox15_raw (adReplayBox15_checked t ht)
#print axioms signedPoissonAdaptiveBoxBounds
#print axioms signedPoissonAdaptiveFirst16
end AgrawalIV1
