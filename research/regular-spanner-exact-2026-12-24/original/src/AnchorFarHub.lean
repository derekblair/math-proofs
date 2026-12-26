import CommonTwoOrder
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem wing_far_hub (G F:SimpleGraph V) [DecidableRel G.Adj]
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (a b x:V) (hab0:¬G.Adj a b)
 (hx:x∈wing G a b) (hPure:∀ z∈common G a b,G.neighborFinset z={a,b})
 (hno:∀ z∈wing G b a,¬G.Adj x z):F.Adj x b := by
  obtain ⟨hxa,hxb,hxA,hxB⟩:=wing_mem G a b x hx
  by_contra hF
  rcases hseed x b hxb hF with h|⟨z,h1,h2⟩
  · exact hxB h
  have hza:z≠a:=fun h=>hab0 (h ▸ h2)
  have hzb:z≠b:=h2.ne
  have hZB:z∈hubNeighbors G b a:=mem_erase.mpr ⟨hza,(G.mem_neighborFinset b z).mpr h2.symm⟩
  by_cases hZA:z∈hubNeighbors G a b
  · have hh:x∈G.neighborFinset z:=(G.mem_neighborFinset z x).mpr h1.symm
    rw [hPure z (mem_inter.mpr ⟨hZA,hZB⟩),mem_insert,mem_singleton] at hh
    exact hh.elim hxa hxb
  · exact hno z (mem_sdiff.mpr ⟨hZB,hZA⟩) h1
theorem residual_far_hub (G F:SimpleGraph V) [DecidableRel G.Adj]
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (a b x:V) (hx:x∈residual G a b)
 (hPure:∀ z∈common G a b,G.neighborFinset z={a,b})
 (hno:∀ z∈wing G a b,¬G.Adj x z):F.Adj x a := by
  obtain ⟨hxa,hxb,hxA,hxB⟩:=residual_mem G a b x hx
  by_contra hF
  rcases hseed x a hxa hF with h|⟨z,h1,h2⟩
  · exact hxA h
  have hzb:z≠b:=fun h=>hxB (h ▸ h1)
  have hZA:z∈hubNeighbors G a b:=mem_erase.mpr ⟨hzb,(G.mem_neighborFinset a z).mpr h2.symm⟩
  by_cases hZB:z∈hubNeighbors G b a
  · have hh:x∈G.neighborFinset z:=(G.mem_neighborFinset z x).mpr h1.symm
    rw [hPure z (mem_inter.mpr ⟨hZA,hZB⟩),mem_insert,mem_singleton] at hh
    exact hh.elim hxa hxb
  · exact hno z (mem_sdiff.mpr ⟨hZA,hZB⟩) h1
#print axioms wing_far_hub
#print axioms residual_far_hub
end SeedTwoHub
