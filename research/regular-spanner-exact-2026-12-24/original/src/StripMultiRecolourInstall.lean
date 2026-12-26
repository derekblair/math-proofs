import StripMultiRecolourCounts
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem recolour_component_install {K:Type*} [DecidableEq K]
    {A:Fin n→Fin n→Bool} {W R X:Finset (Fin n)}
    {Q:Fin n→Fin n→Prop} (L:Fin n→K) (chooseX:K→Bool)
    (hR:R⊆W) (hX:X⊆W) (hRX:Disjoint R X)
    (hnear:∀ v∈W,∀ u∈W,stripNear A W v u→L v=L u) :
    ∃ B⊆W,X⊆B ∧ Disjoint R B ∧
      B=X∪((W\R).filter (fun v=>chooseX (L v)=true)) ∧
      ∀ v∈W, recolourWeight A W R X B Q v =
        if chooseX (L v) then recolourWeight A W X R R Q v
        else recolourWeight A W R X X Q v := by
  classical
  let B:=X∪((W\R).filter (fun v=>chooseX (L v)=true))
  have hB:B⊆W := union_subset hX ((filter_subset _ _).trans (sdiff_subset))
  have hXB:X⊆B:=subset_union_left
  have hRB:Disjoint R B := by
    rw [disjoint_union_right]
    refine ⟨hRX,?_⟩
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (mem_sdiff.mp (mem_filter.mp hv').1).2 hv
  refine ⟨B,hB,hXB,hRB,rfl,?_⟩
  intro v hv
  by_cases h:chooseX (L v)=true
  · simp only [h,ite_true]
    have hX':X⊆W\R := by
      intro u hu
      exact mem_sdiff.mpr ⟨hX hu,fun hr=>Finset.disjoint_left.mp hRX hr hu⟩
    have hR':Disjoint R (W\R) := by
      apply Finset.disjoint_left.mpr
      intro u hu hu'
      exact (mem_sdiff.mp hu').2 hu
    rw [recolourWeight_swap hv hR hX hRX]
    apply recolourWeight_local hv hB sdiff_subset hXB hX' hRB hR'
    intro u hu hn
    have huL:=hnear v hv u hu hn
    have huT : chooseX (L u)=true := by rw [←huL]; exact h
    simp [B,hu,huT,mem_sdiff]
    exact fun hux hr=>Finset.disjoint_left.mp hRX hr hux
  · simp only [h]
    apply recolourWeight_local hv hB hX hXB Subset.rfl hRB hRX
    intro u hu hn
    have huL:=hnear v hv u hu hn
    have huT : chooseX (L u)≠true := by rw [←huL]; exact h
    simp [B,huT]
#print axioms recolour_component_install
theorem recolour_component_orientation {V:Type*} [DecidableEq V]
    (R X Y D:Finset V) (old wr : V→ℤ) (ry xy:V→ℕ) {q:ℕ}
    (hRX:Disjoint R X) (hRY:Disjoint R Y) (hXY:Disjoint X Y)
    (hRD:Disjoint R D) (hXD:Disjoint X D) (hYD:Disjoint Y D)
    (hRr:∀ v∈R,wr v≥old v-ry v) (hXr:∀ v∈X,wr v≥old v)
    (hYr:∀ v∈Y,wr v≥(xy v:ℤ))
    (hDr:∀ v∈D,0≤wr v)
    (hY:∀ v∈Y,old v≤q)
    (hsr:∑ v∈R,ry v=∑ v∈Y,ry v)
    (hcomp:∑ v∈Y,ry v≤∑ v∈Y,xy v) :
    (∑ v∈R∪X∪Y∪D,wr v)≥(∑ v∈R∪X∪Y,old v)-(q*Y.card:ℕ) := by
  have h1:Disjoint (R∪X) Y := disjoint_union_left.mpr ⟨hRY,hXY⟩
  have h2:Disjoint (R∪X∪Y) D := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hRD,hXD⟩,hYD⟩
  have hr := sum_le_sum hRr
  have hx := sum_le_sum hXr
  have hy := sum_le_sum hYr
  have hd := sum_nonneg hDr
  have hyo:=sum_le_sum hY
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hr hy hyo
  have hsr' : (∑ v∈R,(ry v:ℤ))=∑ v∈Y,(ry v:ℤ) := by exact_mod_cast hsr
  have hc:(∑ v∈Y,(ry v:ℤ))≤∑ v∈Y,(xy v:ℤ) := by exact_mod_cast hcomp
  rw [sum_union h2,sum_union h1,sum_union hRX,sum_union h1,sum_union hRX]
  push_cast
  linarith only [hr,hx,hy,hd,hyo,hsr',hc]
#print axioms recolour_component_orientation
end WindowStructure
