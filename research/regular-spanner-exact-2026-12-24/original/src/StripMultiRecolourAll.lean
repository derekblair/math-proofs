import StripMultiRecolourFibre
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem recolour_choose_all {K:Type*} [DecidableEq K]
    {A:Fin n→Fin n→Bool} (R X Y D:Finset (Fin n))
    (L:Fin n→K) (Q:Fin n→Fin n→Prop)
    (old:Fin n→ℤ) {p q:ℕ}
    (hRX:Disjoint R X) (hRY:Disjoint R Y) (hXY:Disjoint X Y)
    (hRD:Disjoint R D) (hXD:Disjoint X D) (hYD:Disjoint Y D)
    (hnear:∀ v∈R∪X∪Y∪D,∀ u∈R∪X∪Y∪D,stripNear A (R∪X∪Y∪D) v u→L v=L u)
    (hLocalR:∀ v∈R,∀ u∈Y,Q v u→L v=L u)
    (hLocalX:∀ v∈X,∀ u∈Y,Q v u→L v=L u)
    (hLocalYR:∀ v∈Y,∀ u∈R,Q v u→L v=L u)
    (hLocalYX:∀ v∈Y,∀ u∈X,Q v u→L v=L u)
    (hsymR:∀ v∈R,∀ u∈Y,Q v u↔Q u v)
    (hsymX:∀ v∈X,∀ u∈Y,Q v u↔Q u v)
    (hY:∀ v∈Y,old v≤q)
    (hRr:∀ v∈R,recolourWeight A (R∪X∪Y∪D) R X X Q v≥old v-((Y.filter (Q v)).card:ℤ))
    (hXr:∀ v∈X,recolourWeight A (R∪X∪Y∪D) R X X Q v≥old v)
    (hYr:∀ v∈Y,recolourWeight A (R∪X∪Y∪D) R X X Q v≥((X.filter (Q v)).card:ℤ))
    (hDr:∀ v∈D,0≤recolourWeight A (R∪X∪Y∪D) R X X Q v)
    (hRx:∀ v∈R,recolourWeight A (R∪X∪Y∪D) X R R Q v≥old v)
    (hXx:∀ v∈X,recolourWeight A (R∪X∪Y∪D) X R R Q v≥old v-((Y.filter (Q v)).card:ℤ))
    (hYx:∀ v∈Y,recolourWeight A (R∪X∪Y∪D) X R R Q v≥((R.filter (Q v)).card:ℤ))
    (hDx:∀ v∈D,0≤recolourWeight A (R∪X∪Y∪D) X R R Q v)
    (hcapr:∀ v∈R∪X∪Y∪D,recolourWeight A (R∪X∪Y∪D) R X X Q v≤p)
    (hcapx:∀ v∈R∪X∪Y∪D,recolourWeight A (R∪X∪Y∪D) X R R Q v≤p) :
    let W:=R∪X∪Y∪D
    ∃ (orient:K→Bool) (B:Finset (Fin n)), B⊆W ∧ X⊆B ∧ Disjoint R B ∧
      B=X∪((W\R).filter (fun v=>orient (L v)=true)) ∧
      (∀ k,(X.filter (fun v=>L v=k))=∅→ orient k=true) ∧
      (∀ k,(R.filter (fun v=>L v=k))=∅→(X.filter (fun v=>L v=k)).Nonempty→ orient k=false) ∧
      (∀ v∈W,recolourWeight A W R X B Q v≤p) ∧
      (∑ v∈W,recolourWeight A W R X B Q v)≥(∑ v∈R∪X∪Y,old v)-(q*Y.card:ℕ) := by
  classical
  dsimp only
  let W:=R∪X∪Y∪D
  let S:=R∪X∪Y
  let F:=W.image L
  let rk:=fun k=>R.filter (fun v=>L v=k)
  let xk:=fun k=>X.filter (fun v=>L v=k)
  let yk:=fun k=>Y.filter (fun v=>L v=k)
  let A1:=fun k=>∑ v∈yk k,((rk k).filter (Q v)).card
  let A2:=fun k=>∑ v∈yk k,((xk k).filter (Q v)).card
  let orient:=fun k=>decide (A2 k<A1 k ∨ xk k=∅)
  let wr:=recolourWeight A W R X X Q
  let wx:=recolourWeight A W X R R Q
  have hR:R⊆W:=by intro v hv; simp [W,hv]
  have hX:X⊆W:=by intro v hv; simp [W,hv]
  have hS:S⊆W:=subset_union_left
  have hYY:Y⊆W:=by intro v hv; simp [W,hv]
  obtain ⟨B,hB,hXB,hRB,hBeq,hW⟩:=recolour_component_install L orient hR hX hRX hnear
  let w:=recolourWeight A W R X B Q
  have hchooseT : ∀ k,orient k=true→A2 k≤A1 k := by
    intro k hk
    have hh : A2 k<A1 k ∨ xk k=∅ := of_decide_eq_true hk
    rcases hh with h|h
    · omega
    · have he:A2 k=0:=by simp [A2,h]
      omega
  have hchooseF : ∀ k,orient k=false→A1 k≤A2 k := by
    intro k hk
    have hh:¬(A2 k<A1 k ∨ xk k=∅):=of_decide_eq_false hk
    omega
  have hcap : ∀ v∈W,w v≤p := by
    intro v hv
    change recolourWeight A W R X B Q v≤p
    rw [hW v hv]
    split <;> first | exact hcapx v hv | exact hcapr v hv
  have hlocal : ∀ k∈F,(∑ v∈W.filter (fun v=>L v=k),w v)≥
    (∑ v∈S.filter (fun v=>L v=k),old v)-(q*(yk k).card:ℕ) := by
    intro k hk
    cases h:orient k
    · have hh:=recolour_fibre_orientation R X Y D L Q k old wr hRX hRY hXY hRD hXD hYD hRr hXr hYr hDr hY hLocalR hLocalYX hsymR (hchooseF k h)
      have he : ∑ v∈W.filter (fun v=>L v=k),w v=∑ v∈W.filter (fun v=>L v=k),wr v := by
        apply sum_congr rfl
        intro v hv
        have hh:=hW v (mem_filter.mp hv).1
        rw [(mem_filter.mp hv).2,h] at hh
        exact hh
      rw [he]; exact hh
    · have hh:=recolour_fibre_orientation X R Y D L Q k old wx hRX.symm hXY hRY hXD hRD hYD hXx hRx hYx hDx hY hLocalX hLocalYR hsymX (hchooseT k h)
      have he : ∑ v∈W.filter (fun v=>L v=k),w v=∑ v∈W.filter (fun v=>L v=k),wx v := by
        apply sum_congr rfl
        intro v hv
        have hh:=hW v (mem_filter.mp hv).1
        rw [(mem_filter.mp hv).2,h] at hh
        exact hh
      rw [he]
      simpa only [union_comm X R] using hh
  refine ⟨orient,B,hB,hXB,hRB,hBeq,?_,?_,hcap,?_⟩
  · intro k hk; exact decide_eq_true (Or.inr hk)
  · intro k hk hne
    have he:A1 k=0:=by simp [A1,rk,hk]
    have hn:xk k≠∅:=hne.ne_empty
    apply Bool.eq_false_iff.mpr
    intro ht
    have hh: A2 k<A1 k ∨ xk k=∅ := of_decide_eq_true ht
    rcases hh with hh|hh
    · omega
    · exact hn hh
  · have hsum := sum_le_sum hlocal
    rw [sum_sub_distrib] at hsum
    have h1:=sum_fiberwise_of_maps_to (s:=W) (t:=F) (g:=L) (fun v hv=>mem_image_of_mem L hv) w
    have h2:=sum_fiberwise_of_maps_to (s:=S) (t:=F) (g:=L) (fun v hv=>mem_image_of_mem L (hS hv)) old
    have h3: ∑ k∈F,(yk k).card=Y.card := by
      simpa [yk] using (sum_fiberwise_of_maps_to (s:=Y) (t:=F) (g:=L) (fun v hv=>mem_image_of_mem L (hYY hv)) (fun _:Fin n=>(1:ℕ)))
    rw [h1,h2] at hsum
    have h4 : (∑ k∈F,((q*(yk k).card:ℕ):ℤ))=((q*Y.card:ℕ):ℤ) := by
      rw [←Nat.cast_sum,←mul_sum,h3]
    rw [h4] at hsum
    exact hsum
#print axioms recolour_choose_all
end WindowStructure
