import AnchorRelabel
open Finset Classical GraphClassRows WindowStructure SeedTwoHub
namespace ShapeReduction
variable {n:ℕ}
theorem anchorTag_decode (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a b x:Fin n)
    (hab:a≠b) (hv:G.neighborFinset v={a,b}) :
    (anchorTag G v a b x=0↔x=v) ∧ (anchorTag G v a b x=1↔x=a) ∧ (anchorTag G v a b x=2↔x=b) ∧
    (anchorTag G v a b x=3↔x∈wing G a b) ∧ (anchorTag G v a b x=4↔x∈wing G b a) ∧
    (anchorTag G v a b x=5↔x∈residual G a b) ∧ (anchorTag G v a b x=6↔x∈(common G a b).erase v) := by
  classical
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=anchorTag_fibers G v a b hab hv
  have d0:=Finset.ext_iff.mp h0 x
  have d1:=Finset.ext_iff.mp h1 x
  have d2:=Finset.ext_iff.mp h2 x
  have d3:=Finset.ext_iff.mp h3 x
  have d4:=Finset.ext_iff.mp h4 x
  have d5:=Finset.ext_iff.mp h5 x
  have d6:=Finset.ext_iff.mp h6 x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] at d0 d1 d2
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at d3 d4 d5 d6
  exact ⟨d0,d1,d2,d3,d4,d5,d6⟩
theorem anchorTag_hubs (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a b x:Fin n)
    (hab:a≠b) (hv:G.neighborFinset v={a,b}) (hxv:x≠v) (hxa:x≠a) (hxb:x≠b) :
    (G.Adj a x↔anchorTag G v a b x=3∨anchorTag G v a b x=6) ∧
    (G.Adj b x↔anchorTag G v a b x=4∨anchorTag G v a b x=6) := by
  obtain ⟨_,_,_,h3,h4,_,h6⟩:=anchorTag_decode G v a b x hab hv
  constructor
  · rw [h3,h6]
    constructor
    · intro hx
      by_cases hy:G.Adj b x
      · exact Or.inr (mem_erase.mpr ⟨hxv,mem_inter.mpr ⟨mem_erase.mpr ⟨hxb,(G.mem_neighborFinset a x).mpr hx⟩,mem_erase.mpr ⟨hxa,(G.mem_neighborFinset b x).mpr hy⟩⟩⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxb,(G.mem_neighborFinset a x).mpr hx⟩,fun h=>hy ((G.mem_neighborFinset b x).mp (mem_erase.mp h).2)⟩)
    · rintro (hx|hx)
      · exact (wing_mem G a b x hx).2.2.1.symm
      · exact (G.mem_neighborFinset a x).mp (mem_erase.mp (mem_inter.mp (mem_erase.mp hx).2).1).2
  · rw [h4,h6]
    constructor
    · intro hx
      by_cases hy:G.Adj a x
      · exact Or.inr (mem_erase.mpr ⟨hxv,mem_inter.mpr ⟨mem_erase.mpr ⟨hxb,(G.mem_neighborFinset a x).mpr hy⟩,mem_erase.mpr ⟨hxa,(G.mem_neighborFinset b x).mpr hx⟩⟩⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxa,(G.mem_neighborFinset b x).mpr hx⟩,fun h=>hy ((G.mem_neighborFinset a x).mp (mem_erase.mp h).2)⟩)
    · rintro (hx|hx)
      · exact (wing_mem G b a x hx).2.2.1.symm
      · exact (G.mem_neighborFinset b x).mp (mem_erase.mp (mem_inter.mp (mem_erase.mp hx).2).2).2
theorem standardAnchorTag_decode (a b r:ℕ) (x:Fin n) :
    (standardAnchorTag a b r x=0↔x.val=0) ∧
    (standardAnchorTag a b r x=1↔x.val=1) ∧
    (standardAnchorTag a b r x=2↔x.val=2) ∧
    (standardAnchorTag a b r x=3↔3≤x.val∧x.val<3+a) ∧
    (standardAnchorTag a b r x=4↔3+a≤x.val∧x.val<3+a+b) ∧
    (standardAnchorTag a b r x=5↔3+a+b≤x.val∧x.val<3+a+b+r) ∧
    (standardAnchorTag a b r x=6↔3+a+b+r≤x.val) := by
  unfold standardAnchorTag
  split_ifs <;> omega
#print axioms anchorTag_decode
#print axioms anchorTag_hubs
#print axioms standardAnchorTag_decode
end ShapeReduction
