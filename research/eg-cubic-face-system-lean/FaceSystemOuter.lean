import CubicFaceSystem
import StarOuter

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

/-- Every center of a cubic face system admits a genuine simple outer cycle
around its three incident faces, with the exact inclusion-exclusion counts.
In particular the assertion is about all centers, not a supplied local star. -/
theorem CubicFaceSystem.outer_cycle_at (F : CubicFaceSystem G ι)
    (M : V → Bool) (o : V) :
    ∃ (f g h : ι) (S : LocalPolyhedralStar G o) (B : List V),
      f ≠ g ∧ f ≠ h ∧ g ≠ h ∧
      S.F₁₂ = F.word f ∧ S.F₂₃ = F.word g ∧ S.F₁₃ = F.word h ∧
      (∀ z, o ∈ F.word z ↔ z = f ∨ z = g ∨ z = h) ∧
      CycleWord G.Adj B ∧
      B.length + 6 = (F.word f).length + (F.word g).length + (F.word h).length ∧
      B.countP M + (if M o then 3 else 0) +
        (if M S.a then 1 else 0) + (if M S.b then 1 else 0) + (if M S.c then 1 else 0) =
      (F.word f).countP M + (F.word g).countP M + (F.word h).countP M := by
  obtain ⟨f,g,h,S,hfg,hfh,hgh,hf,hg,hh,hfaces⟩ := F.local_star o
  obtain ⟨B,hB,hD,hM⟩ := polyhedral_star_outer G M S
  refine ⟨f,g,h,S,B,hfg,hfh,hgh,hf,hg,hh,hfaces,hB,?_,?_⟩
  · simpa only [hf,hg,hh] using hD
  · simpa only [hf,hg,hh] using hM

#print axioms CubicFaceSystem.outer_cycle_at
end TriangleLift

