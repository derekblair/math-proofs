import MultiCounting
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem shapeB_original_support_count {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (C:Finset I) (col:Fin n→I) (pair:Fin n→Finset I)
    (sup:I→Fin n) (T:I→Finset (Fin n))
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    {b:Fin n} {a c:I} {k p j:ℕ}
    (ha:a∈C) (hc:c∈C) (hac:a≠c)
    (hp:1≤p) (hj:1≤j) (hk:k+2=j+2*p)
    (hb:b∉S∪D) (hSD:Disjoint S D) (hD:D.card=p)
    (hcol:∀ v∈S,col v∈C) (hpair:∀ z∈D,(pair z).card=2∧pair z⊆C)
    (hmain:{a,c}∈D.image pair)
    (hmax:∀ B∈D.image pair,(D.filter (fun v=>pair v=B)).card≤(D.filter (fun v=>pair v={a,c})).card)
    (hs:∀ v u,A v u=A u v) (hl:∀ v,A v v=false)
    (hAQ:∀ v u,A v u=true→Q v u)
    (hcover:∀ v u,Q v u→stripNear A univ v u)
    (hQsym:∀ v u,Q v u↔Q u v)
    (hQloop:∀ v,¬Q v v) (hQdeg:∀ v,(univ.filter (Q v)).card=k)
    (hinj:Function.Injective sup)
    (hsW:∀ i,sup i∉S∪D) (hWT:∀ i,Disjoint (S∪D) (T i))
    (hT:∀ i,(T i).Nonempty) (hsind:∀ i j,A (sup i) (sup j)=false)
    (hleaf:∀ i,∀ l∈T i,∀ x,A l x=true↔x=sup i)
    (hpart:∀ x∉S∪D,∃ i,x∈insert (sup i) (T i))
    (hsingle:∀ v∈S,∀ i,A v (sup i)=true↔col v=i)
    (hdouble:∀ z∈D,∀ i,A z (sup i)=true↔i∈pair z)
    (hdeg:∀ v∈S,∃ u∈S∪D,A v u=true)
    : let N:=1+(insideEdges A (S∪D)).card
      2*p*j≤N*N ∧ j+1-j/(2*p)≤N := by
  let W:=S∪D
  let E:=fun i=>insert (sup i) (T i)
  have hExt:=regular_support_partition W sup T A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i,E i⊆univ\W) ∧ (∀ i j,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i,(E i).card+(W.filter (fun v=>A v (sup i)=true)).card=k+1) ∧
      ∀ v∈W,∀ i,∀ x∈E i,Q v x↔A v (sup i)=true at hExt
  obtain ⟨hE,hEdis,hsize,hQE⟩:=hExt
  have hsize' : ∀ i,(E i).card+((S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z))).card=k+1 := by
    intro i
    have heq : W.filter (fun v=>A v (sup i)=true)=(S.filter (fun v=>col v=i))∪(D.filter (fun z=>i∈pair z)) := by
      ext v
      simp only [W,mem_filter,mem_union]
      constructor
      · rintro ⟨hv|hv,hA⟩
        · exact Or.inl ⟨hv,(hsingle v hv i).mp hA⟩
        · exact Or.inr ⟨hv,(hdouble v hv i).mp hA⟩
      · rintro (⟨hv,hc⟩|⟨hv,hc⟩)
        · exact ⟨Or.inl hv,(hsingle v hv i).mpr hc⟩
        · exact ⟨Or.inr hv,(hdouble v hv i).mpr hc⟩
    rw [←heq]; exact hsize i
  have hsExt : ∀ v∈S,(univ\W).filter (Q v)=E (col v) := by
    intro v hv
    have hvW:v∈W:=mem_union_left _ hv
    ext x
    constructor
    · intro hx
      obtain ⟨hxW,hq⟩:=mem_filter.mp hx
      obtain ⟨i,hi⟩:=hpart x (mem_sdiff.mp hxW).2
      have heq:col v=i := (hsingle v hv i).mp ((hQE v hvW i x hi).mp hq)
      rwa [heq]
    · intro hx
      exact mem_filter.mpr ⟨hE (col v) hx,(hQE v hvW (col v) x hx).mpr ((hsingle v hv _).mpr rfl)⟩
  have hdExt:∀ z∈D,∀ i l,i≠l→pair z={i,l}→(univ\W).filter (Q z)=E i∪E l := by
    intro z hz i l hil hpair'
    have hzW:z∈W:=mem_union_right _ hz
    ext x
    constructor
    · intro hx
      obtain ⟨hxW,hq⟩:=mem_filter.mp hx
      obtain ⟨i',hi'⟩:=hpart x (mem_sdiff.mp hxW).2
      have hm:i'∈pair z := (hdouble z hz i').mp ((hQE z hzW i' x hi').mp hq)
      rw [hpair'] at hm
      rcases mem_insert.mp hm with rfl|hm
      · exact mem_union_left _ hi'
      · have h':i'=l:=mem_singleton.mp hm
        subst i'; exact mem_union_right _ hi'
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_filter.mpr ⟨hE i hx,(hQE z hzW i x hx).mpr ((hdouble z hz i).mpr (by rw [hpair']; simp))⟩
      · exact mem_filter.mpr ⟨hE l hx,(hQE z hzW l x hx).mpr ((hdouble z hz l).mpr (by rw [hpair']; simp))⟩
  exact shapeB_regular_support_count S D C col pair E A Q ha hc hac hp hj hk hb hSD hD hcol hpair hmain hmax hs hl hAQ
    (fun v _ u _=>hcover v u) (fun v _ u _=>hQsym v u) (fun v _=>hQloop v)
    hE hEdis hsize' (fun v _=>hQdeg v) hsExt hdExt hdeg

#print axioms shapeB_original_support_count
theorem shapeA_hub_count {I:Type*} [DecidableEq I] [Fintype I]
    (S D:Finset (Fin n)) (b:Fin n) (base:Fin n→Option I)
    (sup:I→Fin n) (T:I→Finset (Fin n))
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k p j:ℕ}
    (hp:1≤p) (hj:1≤j) (hk:k+2=j+2*p) (hD:D.card=p)
    (hb:b∉S∪D) (hSD:Disjoint S D) (hbbase:base b=none)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hQsym:∀ x y,Q x y↔Q y x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hinj:Function.Injective sup)
    (hsW:∀ i,sup i∉insert b (S∪D)) (hWT:∀ i,Disjoint (insert b (S∪D)) (T i))
    (hT:∀ i,(T i).Nonempty) (hsind:∀ i l,A (sup i) (sup l)=false)
    (hleaf:∀ i,∀ l∈T i,∀ x,A l x=true↔x=sup i)
    (hpart:∀ x∉insert b (S∪D),∃ i,x∈insert (sup i) (T i))
    (hbase:∀ v∈insert b (S∪D),∀ i,A v (sup i)=true↔base v=some i)
    (hHub:univ.filter (Q b)=nbr A b)
    (hHubN:∀ v∈S∪D,A v b=true↔v∈D∨base v=none)
    (hDbase:∀ z∈D,∃ i,base z=some i)
    (hdeg:∀ v∈S,∃ u∈S∪D,A v u=true)
    : let N:=1+(insideEdges A (S∪D)).card
      2*p*j≤N*N ∧ j+1-j/(2*p)≤N := by
  let pair:Fin n→Finset (Option I):=fun z=>{none,base z}
  let E:Option I→Finset (Fin n):=fun i=>match i with
    | none=>{b}
    | some l=>insert (sup l) (T l)
  have hExt:=shapeA_augmented_exterior S D b base sup T A Q hb hSD hbbase hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart hbase hHub hHubN hDbase
  change (∀ i,E i⊆univ\(S∪D))∧(∀ i l,i≠l→Disjoint (E i) (E l))∧
    (∀ i,(E i).card+((S.filter (fun v=>base v=i))∪(D.filter (fun z=>i∈pair z))).card=k+1)∧
    (∀ v∈S,(univ\(S∪D)).filter (Q v)=E (base v))∧
    (∀ z∈D,∀ i l,i≠l→pair z={i,l}→(univ\(S∪D)).filter (Q z)=E i∪E l) at hExt
  obtain ⟨hE,hEdis,hsize,hES,hED⟩:=hExt
  have hpair:∀ z∈D,(pair z).card=2∧pair z⊆univ := by
    intro z hz
    obtain ⟨i,hi⟩:=hDbase z hz
    refine ⟨?_,subset_univ _⟩
    change ({none,base z}:Finset (Option I)).card=2
    rw [hi,card_pair (by simp : (none:Option I)≠some i)]
  have hDne:D.Nonempty:=card_pos.mp (by omega)
  obtain ⟨B,hB,hmax⟩:=exists_max_image (D.image pair) (fun B=>(D.filter (fun z=>pair z=B)).card) (hDne.image _)
  obtain ⟨z,hz,hzB⟩:=mem_image.mp hB
  obtain ⟨a,c,hac,hB'⟩:=card_eq_two.mp (by rw [←hzB]; exact (hpair z hz).1 : B.card=2)
  rw [hB'] at hB hmax
  exact shapeB_regular_support_count S D univ base pair E A Q (mem_univ a) (mem_univ c) hac hp hj hk hb hSD hD
    (fun _ _=>mem_univ _) hpair hB hmax hs hl hAQ (fun v _ u _=>hcover v u) (fun v _ u _=>hQsym v u) (fun v _=>hQloop v)
    hE hEdis hsize (fun v _=>hQdeg v) hES hED hdeg

#print axioms shapeA_hub_count
end WindowStructure
