namespace AgrawalIV1.JointCover
open BinomialAngularKL Real

theorem eRat_sound {b : Box} {T p : ℝ} (hT : 0 < T) (hp : 0 < p) (hp' : p < 1)
    (hr0 : 0 ≤ b.rl) (hs0 : 0 ≤ b.sl) (ht0 : 0 ≤ (tLo b:ℝ))
    (hl : (tLo b:ℝ) ≤ T) (hu : T ≤ (tHi b:ℝ))
    (hrr : (b.rl:ℝ) ≤ T*angle p) (hss : (b.sl:ℝ) ≤ T*(π/2-angle p)) :
    centeredEndpoint T p ≤ (eRat b:ℝ) := by
  have ho : 0 < (tHi b:ℝ) := hT.trans_le hu
  have hq : (0:ℚ) < tHi b := by exact_mod_cast ho
  have ht1 : 0 ≤ tLo b := by exact_mod_cast ht0
  unfold eRat
  rw [if_neg hq.ne',Rat.cast_min]
  apply le_min
  · have H := centeredEndpoint_box_concave hp hp' ht1 hl
    have he : log2Lo = (693147/1000000:ℚ) := by norm_num [log2Lo]
    rw [he]
    simpa [expRecip,endpointRecip,Rat.cast_max] using H
  · have H := centeredEndpoint_box_bound hT hp hp' hu hr0 hs0 hrr hss
    simpa [eOne,expRecip,endpointRecip] using H

theorem centeredEndpoint_nonneg {T p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    0 ≤ centeredEndpoint T p := by unfold centeredEndpoint; positivity

#print axioms eRat_sound
end AgrawalIV1.JointCover
