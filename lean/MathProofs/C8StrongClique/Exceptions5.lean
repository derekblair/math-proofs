import MathProofs.C8StrongClique.Plans5At0

namespace C8Profile
open C8Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem special5 : ∀ x ∈ cases5, Closed 5 x.1 x.2 := by
  intro x hx
  simp only [cases5, List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact plan5_0_5_bound

end C8Profile
