import StripMultiRecolourInstall
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem recolour_fibre_orientation {K:Type*} [DecidableEq K]
    (R X Y D:Finset (Fin n)) (L:Fin n→K) (Q:Fin n→Fin n→Prop) (k:K)
    (old wr:Fin n→ℤ) {q:ℕ}
    (hRX:Disjoint R X) (hRY:Disjoint R Y) (hXY:Disjoint X Y)
    (hRD:Disjoint R D) (hXD:Disjoint X D) (hYD:Disjoint Y D)
    (hRr:∀ v∈R,wr v≥old v-((Y.filter (Q v)).card:ℤ))
    (hXr:∀ v∈X,wr v≥old v)
    (hYr:∀ v∈Y,wr v≥((X.filter (Q v)).card:ℤ))
    (hDr:∀ v∈D,0≤wr v) (hY:∀ v∈Y,old v≤q)
    (hLocalR:∀ v∈R,∀ u∈Y,Q v u→L v=L u)
    (hLocalY:∀ v∈Y,∀ u∈X,Q v u→L v=L u)
    (hsym:∀ v∈R,∀ u∈Y,Q v u↔Q u v)
    (hcomp:∑ v∈Y.filter (fun v=>L v=k),((R.filter (fun u=>L u=k)).filter (Q v)).card ≤
        ∑ v∈Y.filter (fun v=>L v=k),((X.filter (fun u=>L u=k)).filter (Q v)).card) :
    (∑ v∈(R∪X∪Y∪D).filter (fun v=>L v=k),wr v)≥
      (∑ v∈(R∪X∪Y).filter (fun v=>L v=k),old v)-
      (q*(Y.filter (fun v=>L v=k)).card:ℕ) := by
  let Rk:=R.filter (fun v=>L v=k)
  let Xk:=X.filter (fun v=>L v=k)
  let Yk:=Y.filter (fun v=>L v=k)
  let Dk:=D.filter (fun v=>L v=k)
  have hR:Rk⊆R:=filter_subset _ _
  have hX:Xk⊆X:=filter_subset _ _
  have hY':Yk⊆Y:=filter_subset _ _
  have hD:Dk⊆D:=filter_subset _ _
  have hr:∀ v∈Rk,wr v≥old v-((Yk.filter (Q v)).card:ℤ) := by
    intro v hv
    have hh:=hRr v (hR hv)
    have he:=recolour_partner_local Y L Q v (k:=k) (by
      intro u hu hQ
      rw [←hLocalR v (hR hv) u hu hQ]
      exact (mem_filter.mp hv).2)
    rwa [he] at hh
  have hy:∀ v∈Yk,wr v≥((Xk.filter (Q v)).card:ℤ) := by
    intro v hv
    have hh:=hYr v (hY' hv)
    have he:=recolour_partner_local X L Q v (k:=k) (by
      intro u hu hQ
      rw [←hLocalY v (hY' hv) u hu hQ]
      exact (mem_filter.mp hv).2)
    rwa [he] at hh
  have hrec:=recolour_partner_reciprocal Rk Yk Q (fun v hv u hu=>hsym v (hR hv) u (hY' hu))
  have h:=recolour_component_orientation Rk Xk Yk Dk old wr (fun v=>
      if v∈Rk then (Yk.filter (Q v)).card else (Rk.filter (Q v)).card)
      (fun v=>(Xk.filter (Q v)).card)
      (hRX.mono hR hX) (hRY.mono hR hY') (hXY.mono hX hY')
      (hRD.mono hR hD) (hXD.mono hX hD) (hYD.mono hY' hD)
      (by intro v hv; simp only [ite_eq_left hv]; exact hr v hv)
      (fun v hv=>hXr v (hX hv)) hy (fun v hv=>hDr v (hD hv)) (fun v hv=>hY v (hY' hv))
  have hnot:∀ v∈Yk,v∉Rk:=fun v hv hr=>Finset.disjoint_left.mp hRY (hR hr) (hY' hv)
  have hRsum : ∑ v∈Rk,(if v∈Rk then (Yk.filter (Q v)).card else (Rk.filter (Q v)).card)=∑ v∈Rk,(Yk.filter (Q v)).card := by
    apply sum_congr rfl; intro v hv; simp [hv]
  have hYsum : ∑ v∈Yk,(if v∈Rk then (Yk.filter (Q v)).card else (Rk.filter (Q v)).card)=∑ v∈Yk,(Rk.filter (Q v)).card := by
    apply sum_congr rfl; intro v hv; simp [hnot v hv]
  rw [hRsum,hYsum] at h
  have hh:=h hrec hcomp
  have he1 : (R∪X∪Y∪D).filter (fun v=>L v=k)=Rk∪Xk∪Yk∪Dk := by
    ext v; simp [Rk,Xk,Yk,Dk]; tauto
  have he2 : (R∪X∪Y).filter (fun v=>L v=k)=Rk∪Xk∪Yk := by
    ext v; simp [Rk,Xk,Yk]; tauto
  rwa [he1,he2]
#print axioms recolour_fibre_orientation
end WindowStructure
