import StripMultiVertex
open Finset GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem stripMulti_actual_components {A : Fin n→Fin n→Bool} {W S : Finset (Fin n)} {b : Fin n}
    (hb:b∉W) (hSW:S⊆W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hdeg:∀ v∈S,∃ u∈W,A v u=true) :
    ∃ L : Fin n→Fin n,
      (∀ v∈W,∀ u∈W,stripNear A W v u→L v=L u) ∧
      (∑ k∈S.image L,max 1 ((S.filter (fun v=>L v=k)).card-1))≤(insideEdges A W).card := by
  classical
  let J:=inducedAdj A W
  let B:=roots J b W
  let C:=comp J b
  have hsym:=inducedAdj_symm (W:=W) hs
  have hex : ∀ v:Fin n,∃ k:Fin n,v∈W→k∈B ∧ v∈C k := by
    intro v
    by_cases hv:v∈W
    · have hvb:v≠b:=fun h=>hb (h ▸ hv)
      obtain ⟨k,hk,hvk⟩:=root_exists hsym (mem_erase.mpr ⟨hvb,hv⟩)
      exact ⟨k,fun _=>⟨hk,comp_mem.mpr ⟨hvb,reach_symm hsym hvk⟩⟩⟩
    · exact ⟨b,fun h=>(hv h).elim⟩
  choose L hL using hex
  have hroot : ∀ v∈W,L v∈B := fun v hv=>(hL v hv).1
  have hmem : ∀ v∈W,v∈C (L v) := fun v hv=>(hL v hv).2
  have hnear : ∀ v∈W,∀ u∈W,stripNear A W v u→L v=L u := by
    intro v hv u hu h
    have hq: L v∈W := (mem_erase.mp (mem_filter.mp (hroot v hv)).1).2
    have hh:=generic_near_component hb hq (hmem v hv) hu h
    exact root_sep hsym (hroot v hv) (hroot u hu)
      ((comp_mem.mp hh).2.trans (reach_symm hsym (comp_mem.mp (hmem u hu)).2))
  refine ⟨L,hnear,?_⟩
  have him : S.image L⊆B := by
    intro k hk; obtain ⟨v,hv,rfl⟩:=mem_image.mp hk; exact hroot v (hSW hv)
  have hlocal : ∀ k∈S.image L,max 1 ((S.filter (fun v=>L v=k)).card-1)≤(insideEdges A (C k)).card := by
    intro k hk
    obtain ⟨v,hv,hvk⟩:=mem_image.mp hk
    have hkB:=him hk
    have hvC:=hmem v (hSW hv)
    rw [hvk] at hvC
    have hsub : S.filter (fun v=>L v=k)⊆C k := by
      intro u hu
      have hh:=hmem u (hSW (mem_filter.mp hu).1)
      rwa [(mem_filter.mp hu).2] at hh
    have hcard:=card_le_card hsub
    have hsize:=centre_component_size hs hl hkB
    change (C k).card≤(insideEdges A (C k)).card+1 at hsize
    obtain ⟨u,hu,hvu⟩:=hdeg v hv
    have huC:=hmem u hu
    have huvL:=hnear v (hSW hv) u hu (Or.inr (Or.inl hvu))
    rw [←huvL,hvk] at huC
    have he : edgeLabel v u∈insideEdges A (C k) := by
      apply mem_filter.mpr
      refine ⟨(edgeLabel_mem hs hl _ _).2 hvu,?_⟩
      rcases le_total v u with hvu'|huv'
      · simp [edgeLabel,min_eq_left hvu',max_eq_right hvu',hvC,huC]
      · simp [edgeLabel,min_eq_right huv',max_eq_left huv',hvC,huC]
    have hpos:=card_pos.mpr ⟨_,he⟩
    omega
  calc
    _ ≤ ∑ k∈S.image L,(insideEdges A (C k)).card := sum_le_sum hlocal
    _ ≤ ∑ k∈B,(insideEdges A (C k)).card := sum_le_sum_of_subset_of_nonneg him (fun _ _ _=>Nat.zero_le _)
    _ = _ := by
      have h:=centre_component_edges (W:=W) (z:=b) hs
      rw [erase_eq_of_notMem hb] at h
      exact h
#print axioms stripMulti_actual_components
def multiWeight {I:Type*} [DecidableEq I] (D:Finset (Fin n)) (pair:Fin n→Finset I)
    (col:Fin n→I) (Q:Fin n→Fin n→Prop) [DecidableRel Q] (v:Fin n) : ℤ := ((D.filter (fun z=>col v∈pair z ∧ ¬Q v z)).card:ℤ) -
    (D.filter (fun z=>col v∉pair z ∧ Q v z)).card

theorem stripMulti_actual_frame_bounds {I:Type*} [DecidableEq I]
    {A:Fin n→Fin n→Bool} {W S D:Finset (Fin n)} {b:Fin n}
    (C:Finset I) (col:Fin n→I) (pair:Fin n→Finset I)
    (Q:Fin n→Fin n→Prop) [DecidableRel Q]
    {p r:ℕ} {a c:I} (ha:a∈C) (hc:c∈C) (hac:a≠c)
    (hp:3≤p) (hr:p≤r) (hr':r≤2*p-3)
    (hb:b∉W) (hSW:S⊆W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hdeg:∀ v∈S,∃ u∈W,A v u=true)
    (hcol:∀ v∈S,col v∈C) (hD:D.card=p)
    (hpair:∀ v∈D,(pair v).card=2 ∧ pair v⊆C)
    (hmain:{a,c}∈D.image pair)
    (hmax:∀ B∈D.image pair,(D.filter (fun v=>pair v=B)).card≤(D.filter (fun v=>pair v={a,c})).card)
    (hcross:∀ v∈S,∀ u∈S,col v≠col u→Q v u→stripNear A W v u)
    (hidentity:∀ v∈S,multiWeight D pair col Q v =
        ((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ) -
        (S.filter (fun u=>u≠v ∧ col u=col v ∧ ¬Q v u)).card)
    (hdemand:((p*(2*p+r)+∑ B∈D.image pair,
        (D.filter (fun v=>pair v=B)).card*(p-(D.filter (fun v=>pair v=B)).card):ℕ):ℤ)≤∑ v∈S,multiWeight D pair col Q v)
    (hnonpart:∀ z∈D,2*p+r≤(S.filter (fun v=>¬Q z v)).card)
    (he:(insideEdges A W).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r)) :
    let q:=p-(D.filter (fun v=>pair v={a,c})).card
    let Y:=(S.filter (fun v=>col v≠a ∧ col v≠c)).card
    2*q≤p ∧ 4*S.card≤4*(2*p+r)+3*p ∧ Y≤p+1-q ∧ Y≤2*(p-q) ∧
      (∀ z∈D,(S.filter (Q z)).card≤p) := by
  classical
  dsimp only
  let P:=fun i=>(D.filter (fun v=>i∈pair v)).card
  let o:=fun B=>(D.filter (fun v=>pair v=B)).card
  let q:=p-o {a,c}
  let Y:=(S.filter (fun v=>col v≠a ∧ col v≠c)).card
  let penalty:=∑ B∈D.image pair,o B*(p-o B)
  have hqp:q≤p:=Nat.sub_le _ _
  have ho : o {a,c}≤p := by rw [←hD]; exact card_le_card (filter_subset _ _)
  have hosum : ∑ B∈D.image pair,o B=p := by
    rw [←hD]
    simpa [o] using (sum_fiberwise_of_maps_to (fun v hv=>mem_image_of_mem pair hv) (fun _:Fin n=>(1:ℕ)))
  have hqeq : o {a,c}=p-q := by dsimp [q]; omega
  have hpen := stripMulti_pair_penalty (D.image pair) o hmain hosum hqeq hqp hmax
  have hcap := stripMulti_double_capacity D C pair (a:=a) (b:=c) hpair
  dsimp only at hcap
  rw [hD] at hcap
  obtain ⟨L,hL,hcost⟩:=stripMulti_actual_components hb hSW hs hl hdeg
  have hlocal : ∀ v∈S,multiWeight D pair col Q v≤(P (col v):ℤ) := by
    intro v hv
    have hsub : D.filter (fun z=>col v∈pair z ∧ ¬Q v z)⊆D.filter (fun z=>col v∈pair z) := by
      intro z hz
      obtain ⟨hzD,hzC,_⟩:=mem_filter.mp hz
      exact mem_filter.mpr ⟨hzD,hzC⟩
    have hh:=card_le_card hsub
    unfold multiWeight
    dsimp [P]
    omega
  have hnear : ∀ v∈S,multiWeight D pair col Q v≤((S.filter (fun u=>L u=L v ∧ col u≠col v ∧ Q v u)).card:ℤ) := by
    intro v hv
    have heq : S.filter (fun u=>col u≠col v ∧ Q v u) = S.filter (fun u=>L u=L v ∧ col u≠col v ∧ Q v u) := by
      ext u
      simp only [mem_filter]
      constructor
      · rintro ⟨hu,hne,hQ⟩
        exact ⟨hu,(hL v (hSW hv) u (hSW hu) (hcross v hv u hu (Ne.symm hne) hQ)).symm,hne,hQ⟩
      · rintro ⟨hu,_,hne,hQ⟩; exact ⟨hu,hne,hQ⟩
    rw [hidentity v hv,heq]
    omega
  have hE:∑ k∈S.image L,max 1 ((S.filter (fun v=>L v=k)).card-1)≤2*p+r+HubEndpointCheck.strip p (2*p+r)-2 := by omega
  have hres := stripMulti_signed_regroup S C col L P (multiWeight D pair col Q) Q hp hr hr' hqp ha hc hac hcol hcap.1 hcap.2.1.le hcap.2.2 hlocal hnear hdemand hpen.1 hpen.2 hE
  change 2*q≤p ∧ 4*S.card≤4*(2*p+r)+3*p ∧ Y≤p+1-q ∧ Y≤2*(p-q) at hres
  refine ⟨hres.1,hres.2.1,hres.2.2.1,hres.2.2.2,?_⟩
  intro z hz
  have hn:=hnonpart z hz
  rw [filter_not,card_sdiff_of_subset (filter_subset _ _)] at hn
  omega
#print axioms stripMulti_actual_frame_bounds
end WindowStructure
