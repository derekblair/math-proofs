import StripMultiRecolour
open Finset Classical
namespace WindowStructure
theorem recolour_component_choice {V:Type*} [DecidableEq V]
    (R X Y D:Finset V) (old wr wx : V→ℤ) (ry xy:V→ℕ) {p q:ℕ}
    (hRX:Disjoint R X) (hRY:Disjoint R Y) (hXY:Disjoint X Y)
    (hRD:Disjoint R D) (hXD:Disjoint X D) (hYD:Disjoint Y D)
    (hRr:∀ v∈R,wr v≥old v-ry v) (hXr:∀ v∈X,wr v≥old v)
    (hYr:∀ v∈Y,wr v≥(xy v:ℤ))
    (hDr:∀ v∈D,0≤wr v)
    (hRx:∀ v∈R,wx v≥old v) (hXx:∀ v∈X,wx v≥old v-xy v)
    (hYx:∀ v∈Y,wx v≥(ry v:ℤ))
    (hDx:∀ v∈D,0≤wx v)
    (hY:∀ v∈Y,old v≤q)
    (hsr:∑ v∈R,ry v=∑ v∈Y,ry v)
    (hsx:∑ v∈X,xy v=∑ v∈Y,xy v)
    (hcapr:∀ v∈R∪X∪Y∪D,wr v≤p)
    (hcapx:∀ v∈R∪X∪Y∪D,wx v≤p) :
    ∃ w:V→ℤ,(w=wr ∨ w=wx) ∧
      (∀ v∈R∪X∪Y∪D,w v≤p) ∧
      (∑ v∈R∪X∪Y∪D,w v)≥(∑ v∈R∪X∪Y,old v)-(q*Y.card:ℕ) := by
  have h1:Disjoint (R∪X) Y := disjoint_union_left.mpr ⟨hRY,hXY⟩
  have h2:Disjoint (R∪X∪Y) D := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hRD,hXD⟩,hYD⟩
  have hr := sum_le_sum hRr
  have hx := sum_le_sum hXr
  have hy := sum_le_sum hYr
  have hd := sum_nonneg hDr
  have hr' := sum_le_sum hRx
  have hx' := sum_le_sum hXx
  have hy' := sum_le_sum hYx
  have hd' := sum_nonneg hDx
  have hyo:=sum_le_sum hY
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hr hx' hy hyo
  have hsr' : (∑ v∈R,(ry v:ℤ))=∑ v∈Y,(ry v:ℤ) := by exact_mod_cast hsr
  have hsx' : (∑ v∈X,(xy v:ℤ))=∑ v∈Y,(xy v:ℤ) := by exact_mod_cast hsx
  by_cases hc:(∑ v∈Y,(ry v:ℤ))≤∑ v∈Y,(xy v:ℤ)
  · refine ⟨wr,Or.inl rfl,hcapr,?_⟩
    rw [sum_union h2,sum_union h1,sum_union hRX,sum_union h1,sum_union hRX]
    push_cast
    linarith only [hr,hx,hy,hd,hyo,hsr',hsx',hc]
  · refine ⟨wx,Or.inr rfl,hcapx,?_⟩
    rw [sum_union h2,sum_union h1,sum_union hRX,sum_union h1,sum_union hRX]
    push_cast
    linarith only [hr',hx',hy',hd',hyo,hsr',hsx',hc]
#print axioms recolour_component_choice
end WindowStructure
