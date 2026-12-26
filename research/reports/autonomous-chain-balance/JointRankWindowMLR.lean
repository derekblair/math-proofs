import Lean
namespace JointRankWindowMLR

theorem no_collision (old target moved : Int)
    (h : old ≤ target) (hm : target < moved) :
    old < moved := by omega

theorem mixed_release_deadline_nonempty (r₀ d₀ d₁ L H : Int)
    (h : r₀ ≤ d₀) (hr : r₀ ≤ H) (hd : L ≤ d₀) (hj : L ≤ H)
    (hm : d₀ ≤ d₁) : max r₀ L ≤ min d₁ H := by
  simp only [Int.max_def, Int.min_def]
  split <;> split <;> omega

theorem opposite_exclusive_impossible (moved unmoved r h : Int)
    (hmove : unmoved < moved) (habs : h < unmoved)
    (hr : moved ≤ r) (hin : r ≤ h) : False := by omega

theorem endpoint_nonempty_right (ra da rb db m : Int)
    (hda : 1 ≤ da) (hd : da ≤ db) (hrb : rb ≤ m-1) (hraw : rb ≤ db)
    (hm : 1 ≤ m) : max rb 1 ≤ min db m := by
  simp only [Int.max_def, Int.min_def]
  split <;> split <;> omega

theorem endpoint_nonempty_left (ra da rb m : Int)
    (hda : 1 ≤ da) (hr : ra ≤ rb) (hrb : rb ≤ m-1)
    (hraw : ra ≤ da) (hm : 1 ≤ m) : max ra 0 ≤ min da (m-1) := by
  simp only [Int.max_def, Int.min_def]
  split <;> split <;> omega

#print axioms no_collision
#print axioms mixed_release_deadline_nonempty
#print axioms opposite_exclusive_impossible
#print axioms endpoint_nonempty_right
#print axioms endpoint_nonempty_left
end JointRankWindowMLR
