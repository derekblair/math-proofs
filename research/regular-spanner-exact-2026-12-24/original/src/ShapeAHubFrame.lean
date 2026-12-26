import ShapeAOneK
import MultiCountingModels
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
variable {n:ℕ}
theorem shapeA_full_hub_frame {I:Type*} [DecidableEq I]
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (b:Fin n) (col:Fin n→Option I)
    {d p:ℕ} (hd:1≤d) (hp:1≤p) (hb:b∈U) (hUW:U⊆W) (hU:U.card=d)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hUQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hcol:∀ x∈W,col x=none↔x∈U)
    (hdeg:∀ x∈W,if x∈U then 2≤(nbr A x∩W).card else 1≤(nbr A x∩W).card)
    (hHub:(nbr A b).card=d+p-1)
    (hAdj:∀ x∈U.erase b,A b x=true) :
    let D:=nbr A b\U
    let S:=W.erase b\D
    b∉S∪D ∧ Disjoint S D ∧ insert b (S∪D)=W ∧ D.card=p ∧
    col b=none ∧ univ.filter (Q b)=nbr A b ∧
    (∀ v∈S∪D,A v b=true↔v∈D∨col v=none) ∧
    (∀ z∈D,∃ i,col z=some i) ∧
    ∀ v∈S,∃ u∈S∪D,A v u=true := by
  let D:=nbr A b\U
  let S:=W.erase b\D
  have hNW:nbr A b⊆W:=fun x hx=>hUQW b hb x (hAQ b x (mem_filter.mp hx).2)
  have hbN:b∉nbr A b:=by simp [nbr,hl]
  have hDsub:D⊆W.erase b:=by
    intro x hx
    exact mem_erase.mpr ⟨fun he=>hbN (he ▸ (mem_sdiff.mp hx).1),hNW (mem_sdiff.mp hx).1⟩
  have hSD:Disjoint S D:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 hy
  have hpart:S∪D=W.erase b:=sdiff_union_of_subset hDsub
  have hWb:b∈W:=hUW hb
  have hpart':insert b (S∪D)=W:=by rw [hpart,insert_erase hWb]
  have hbSD:b∉S∪D:=by rw [hpart]; simp
  have hUN:U.erase b⊆nbr A b:=fun x hx=>mem_filter.mpr ⟨mem_univ _,hAdj x hx⟩
  have hND: nbr A b∩U=U.erase b:=by
    ext x
    simp only [mem_inter,mem_erase]
    exact ⟨fun h=>⟨fun he=>hbN (he ▸ h.1),h.2⟩,fun h=>⟨hUN (mem_erase.mpr h),h.2⟩⟩
  have hDc:D.card+(nbr A b∩U).card=(nbr A b).card:=by
    exact card_sdiff_add_card_inter _ _
  rw [hND,card_erase_of_mem hb,hU,hHub] at hDc
  have hD:D.card=p:=by omega
  have hQeq:univ.filter (Q b)=nbr A b:=by
    have hsub:nbr A b⊆univ.filter (Q b):=fun x hx=>mem_filter.mpr ⟨mem_univ _,hAQ b x (mem_filter.mp hx).2⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hQdeg,hHub])).symm
  refine ⟨hbSD,hSD,hpart',hD,(hcol b hWb).mpr hb,hQeq,?_,?_,?_⟩
  · intro v hv
    have hvW:v∈W:=(mem_erase.mp (hpart ▸ hv)).2
    have hvne:v≠b:=(mem_erase.mp (hpart ▸ hv)).1
    rw [hs v b]
    constructor
    · intro hA
      by_cases hu:v∈U
      · exact Or.inr ((hcol v hvW).mpr hu)
      · exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hA⟩,hu⟩)
    · rintro (hvD|hc)
      · exact (mem_filter.mp (mem_sdiff.mp hvD).1).2
      · exact hAdj v (mem_erase.mpr ⟨hvne,(hcol v hvW).mp hc⟩)
  · intro z hz
    have hzW:z∈W := (mem_erase.mp (hDsub hz)).2
    have hzU:z∉U:=(mem_sdiff.mp hz).2
    cases hco:col z with
    | none => exact (hzU ((hcol z hzW).mp hco)).elim
    | some i => exact ⟨i,rfl⟩
  · intro v hv
    have hvW:v∈W:=(mem_erase.mp (mem_sdiff.mp hv).1).2
    let N:=nbr A v∩W
    have hN:(N.erase b).Nonempty:=by
      by_cases hu:v∈U
      · have hh:=hdeg v hvW
        simp [hu] at hh
        change 2≤N.card at hh
        have hsub : N⊆insert b (N.erase b):=by
          intro u hu
          by_cases he:u=b
          · simp [he]
          · exact mem_insert_of_mem (mem_erase.mpr ⟨he,hu⟩)
        have hh2:=card_le_card hsub
        have hi:=card_insert_le (s:=N.erase b) (a:=b)
        exact card_pos.mp (by omega)
      · have hh:=hdeg v hvW
        simp [hu] at hh
        have hnot:b∉N:=by
          intro hn
          have hA:A v b=true:=by simpa [N,nbr] using (mem_inter.mp hn).1
          have hvD:v∈D:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hs]; exact hA⟩,hu⟩
          exact (mem_sdiff.mp hv).2 hvD
        rw [erase_eq_of_notMem hnot]
        exact hh
    obtain ⟨u,hu⟩:=hN
    obtain ⟨hne,huN⟩:=mem_erase.mp hu
    have huW: u∈W:=(mem_inter.mp huN).2
    exact ⟨u,by rw [hpart]; exact mem_erase.mpr ⟨hne,huW⟩,(mem_filter.mp (mem_inter.mp huN).1).2⟩
#print axioms shapeA_full_hub_frame
end ShapeANoHub
