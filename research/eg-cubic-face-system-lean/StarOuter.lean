import PolyhedralInterface

namespace TriangleLift
variable {V : Type*}

/-- Outer cycle and inclusion-exclusion identities for an arbitrary three-face
star. No facial degree or mark-pattern restriction. -/
theorem polyhedral_star_outer (G : SimpleGraph V) (M : V → Bool) {o : V}
    (F : LocalPolyhedralStar G o) :
    ∃ B : List V, CycleWord G.Adj B ∧
      B.length + 6 = F.F₁₂.length + F.F₂₃.length + F.F₁₃.length ∧
      B.countP M + (if M o then 3 else 0) +
        (if M F.a then 1 else 0) + (if M F.b then 1 else 0) + (if M F.c then 1 else 0) =
      F.F₁₂.countP M + F.F₂₃.countP M + F.F₁₃.countP M := by
  obtain ⟨P,hP,hPO,pP⟩ := extract_sector G F.cycle₁₂ F.sector₁₂
  obtain ⟨Q,hQ,hQO,pQ⟩ := extract_sector G F.cycle₂₃ F.sector₂₃
  obtain ⟨R,hR,hRO,pR⟩ := extract_sector G F.cycle₁₃ F.sector₁₃
  have hPQ := face_interior_disjoint G F.meet₁₂₂₃ hP hPO pP pQ (Or.inr rfl)
  have hPR := face_interior_disjoint G F.meet₁₂₁₃ hP hPO pP pR (Or.inl rfl)
  have hQR := face_interior_disjoint G F.meet₂₃₁₃ hQ hQO pQ pR (Or.inr rfl)
  have ao : F.a ≠ o := fun e => G.loopless.irrefl o ((F.cubic o).mpr (Or.inl e.symm))
  have bo : F.b ≠ o := fun e => G.loopless.irrefl o ((F.cubic o).mpr (Or.inr (Or.inl e.symm)))
  have co : F.c ≠ o := fun e => G.loopless.irrefl o ((F.cubic o).mpr (Or.inr (Or.inr e.symm)))
  have ab := pathWord_endpoints_ne G hP
  have bc := pathWord_endpoints_ne G hQ
  have ac := pathWord_endpoints_ne G hR
  have aQ : F.a ∉ Q := by
    intro ha
    rcases (F.meet₁₂₂₃ _).mp ⟨face_member_start pP,face_member_of_interior pQ ha⟩ with e|e
    · exact ao e
    · exact ab e
  have cP : F.c ∉ P := by
    intro hc
    rcases (F.meet₁₂₂₃ _).mp ⟨face_member_of_interior pP hc,face_member_end pQ⟩ with e|e
    · exact co e
    · exact bc e.symm
  have bR : F.b ∉ R := by
    intro hb
    rcases (F.meet₁₂₁₃ _).mp ⟨face_member_end pP,face_member_of_interior pR hb⟩ with e|e
    · exact bo e
    · exact ab e.symm
  have hpL := face_length pP
  have hqL := face_length pQ
  have hrL := face_length pR
  have hpM := marked_face_count M pP
  have hqM := marked_face_count M pQ
  have hrM := marked_face_count M pR
  refine ⟨_,triple_outer_cycle G hP hQ hR ac aQ cP bR hPQ hPR hQR,?_,?_⟩
  · simp [outerLength]
    omega
  · simp only [outerMarks, List.countP_append, List.countP_cons, List.countP_nil]
    cases ho : M o <;> simp [ho] at hpM hqM hrM ⊢ <;> omega

/-- Every length in the exact triangle-truncation interval of a facial
star boundary is attained by a simple cycle. The interval is read directly
from the three face words and the four shared-vertex marks. -/
theorem polyhedral_star_lift_interval (G : SimpleGraph V) (M : V → Bool)
    (port : V → V → Fin 3) {o : V} (F : LocalPolyhedralStar G o)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    (d m : ℕ)
    (hd : d + 6 = F.F₁₂.length + F.F₂₃.length + F.F₁₃.length)
    (hm : m + (if M o then 3 else 0) +
         (if M F.a then 1 else 0) + (if M F.b then 1 else 0) + (if M F.c then 1 else 0) =
       F.F₁₂.countP M + F.F₂₃.countP M + F.F₁₃.countP M)
    (k : ℕ) (hk : k ≤ m) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧
      W.length = d + m + k := by
  obtain ⟨B, hB, hD, hM⟩ := polyhedral_star_outer G M F
  have dB : B.length = d := by omega
  have mB : B.countP M = m := by omega
  obtain ⟨W, hW, hL⟩ := word_lift G M port hmarked hunmarked hB k (by rwa [mB])
  exact ⟨W, hW, by simpa only [dB, mB] using hL⟩

#print axioms polyhedral_star_outer
#print axioms polyhedral_star_lift_interval
end TriangleLift

