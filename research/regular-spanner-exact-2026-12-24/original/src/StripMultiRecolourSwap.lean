import StripMultiRecolourCases
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem recolourWeight_swap {A:Fin n→Fin n→Bool} {W R X:Finset (Fin n)} {Q:Fin n→Fin n→Prop}
    {v:Fin n} (hv:v∈W) (hR:R⊆W) (hX:X⊆W) (hRX:Disjoint R X) :
    recolourWeight A W X R R Q v = recolourWeight A W R X (W\R) Q v := by
  unfold recolourWeight
  have hX' : X⊆W\R := by
    intro u hu
    exact mem_sdiff.mpr ⟨hX hu,fun hr=>Finset.disjoint_left.mp hRX hr hu⟩
  have hR' : Disjoint R (W\R) := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    exact (mem_sdiff.mp hu').2 hu
  rw [recolour_weight_eq hv hR Subset.rfl hRX.symm,
      recolour_weight_eq hv (sdiff_subset) hX' hR']
  have he : (if v∈R then W\R else R)=(if v∈W\R then W\(W\R) else W\R) := by
    by_cases h:v∈R
    · have h':v∉W\R:=fun hh=>(mem_sdiff.mp hh).2 h
      simp [h,h']
    · have h':v∈W\R:=mem_sdiff.mpr ⟨hv,h⟩
      rw [ite_eq_right h,ite_eq_left h',Finset.sdiff_sdiff_eq_self hR]
  rw [he]
  have ho : W.filter (fun u=>v≠u∧¬Q v u∧((v∈X∧u∈X)∨(v∈R∧u∈R))) =
    W.filter (fun u=>v≠u∧¬Q v u∧((v∈R∧u∈R)∨(v∈X∧u∈X))) := by
    ext u; simp [or_comm]
  rw [ho]
#print axioms recolourWeight_swap
end WindowStructure
