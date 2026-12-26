import RegularSupportSaturation
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem shapeA_augmented_exterior {I:Type*} [DecidableEq I]
    (S D:Finset (Fin n)) (b:Fin n) (base:Fin n→Option I)
    (sup:I→Fin n) (T:I→Finset (Fin n))
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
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
    (_hDbase:∀ z∈D,∃ i,base z=some i) :
    let E:Option I→Finset (Fin n) := fun i=>match i with
      | none=>{b}
      | some l=>insert (sup l) (T l)
    let pair:Fin n→Finset (Option I):=fun z=>{none,base z}
    (∀ i,E i⊆univ\(S∪D)) ∧
    (∀ i l,i≠l→Disjoint (E i) (E l)) ∧
    (∀ i,(E i).card+((S.filter (fun v=>base v=i))∪(D.filter (fun z=>i∈pair z))).card=k+1) ∧
    (∀ v∈S,(univ\(S∪D)).filter (Q v)=E (base v)) ∧
    (∀ z∈D,∀ i l,i≠l→pair z={i,l}→(univ\(S∪D)).filter (Q z)=E i∪E l) := by
  let W:=S∪D
  let W0:=insert b W
  let E0:=fun i=>insert (sup i) (T i)
  let E:Option I→Finset (Fin n):=fun i=>match i with
    | none=>{b}
    | some l=>E0 l
  let pair:Fin n→Finset (Option I):=fun z=>{none,base z}
  have hWW0:W⊆W0:=subset_insert _ _
  have hExt:=regular_support_partition W0 sup T A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i,E0 i⊆univ\W0) ∧ (∀ i l,i≠l→Disjoint (E0 i) (E0 l)) ∧
    (∀ i,(E0 i).card+(W0.filter (fun v=>A v (sup i)=true)).card=k+1) ∧
    ∀ v∈W0,∀ i,∀ x∈E0 i,Q v x↔A v (sup i)=true at hExt
  obtain ⟨hE0,hE0dis,hsize0,hQE0⟩:=hExt
  have hE:∀ i,E i⊆univ\W := by
    intro i x hx
    cases i with
    | none =>
      have he:x=b:=mem_singleton.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,by rw [he]; exact hb⟩
    | some i =>
      have hxo:=mem_sdiff.mp (hE0 i hx)
      exact mem_sdiff.mpr ⟨hxo.1,fun h=>hxo.2 (hWW0 h)⟩
  have hEdis:∀ i l,i≠l→Disjoint (E i) (E l) := by
    intro i l hne
    cases i <;> cases l
    · exact (hne rfl).elim
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      have h:x=b:=mem_singleton.mp hx
      exact (mem_sdiff.mp (hE0 _ hx')).2 (by rw [h]; exact mem_insert_self _ _)
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      have h:x=b:=mem_singleton.mp hx'
      exact (mem_sdiff.mp (hE0 _ hx)).2 (by rw [h]; exact mem_insert_self _ _)
    · exact hE0dis _ _ (fun h=>hne (congrArg some h))
  have hHubQ:∀ v,Q v b↔A v b=true := by
    intro v
    have h : (v∈univ.filter (Q b))↔v∈nbr A b:=by rw [hHub]
    simpa [nbr,hQsym b v,hs b v] using h
  have hN:nbr A b = (S.filter (fun v=>base v=none))∪D := by
    ext x
    simp only [nbr,mem_filter,mem_union,mem_univ,true_and]
    constructor
    · intro hA
      have hxW:x∈W := by
        by_contra! hx
        have hxNE:x≠b := fun h=>by subst x; simp [hl] at hA
        have hxW0:x∉W0 := fun h=>by rcases mem_insert.mp h with he|he; exact hxNE he; exact hx he
        obtain ⟨i,hi⟩:=hpart x hxW0
        have hq:=hAQ b x hA
        have hA':A b (sup i)=true := (hQE0 b (mem_insert_self _ _) i x hi).mp hq
        have hh:base b=some i:=(hbase b (mem_insert_self _ _) i).mp hA'
        rw [hbbase] at hh; contradiction
      have h:= (hHubN x hxW).mp (by rwa [hs x b])
      rcases mem_union.mp hxW with hxS|hxD
      · rcases h with hxD|hn
        · exact Or.inr hxD
        · exact Or.inl ⟨hxS,hn⟩
      · exact Or.inr hxD
    · rintro (⟨hxS,hn⟩|hxD)
      · rw [hs]; exact (hHubN x (mem_union_left _ hxS)).mpr (Or.inr hn)
      · rw [hs]; exact (hHubN x (mem_union_right _ hxD)).mpr (Or.inl hxD)
  have hsize : ∀ i,(E i).card+((S.filter (fun v=>base v=i))∪(D.filter (fun z=>i∈pair z))).card=k+1 := by
    intro i
    cases i with
    | none =>
      have hdEq:D.filter (fun z=>none∈pair z)=D := by ext z; simp [pair]
      rw [hdEq,←hN]
      have h:=hQdeg b
      rw [hHub] at h
      simp [E,h,add_comm]
    | some i =>
      have hzEq:D.filter (fun z=>some i∈pair z)=D.filter (fun z=>base z=some i) := by
        ext z; simp [pair,eq_comm]
      have heq:W0.filter (fun v=>A v (sup i)=true)=(S.filter (fun v=>base v=some i))∪(D.filter (fun z=>some i∈pair z)) := by
        rw [hzEq]
        ext v
        simp only [mem_filter,mem_union,W0,W,mem_insert]
        constructor
        · rintro ⟨hv|hvS|hvD,hA⟩
          · subst v
            have hh:base b=some i:=(hbase b (mem_insert_self _ _) i).mp hA
            rw [hbbase] at hh; contradiction
          · exact Or.inl ⟨hvS,(hbase v (mem_insert_of_mem (mem_union_left _ hvS)) i).mp hA⟩
          · exact Or.inr ⟨hvD,(hbase v (mem_insert_of_mem (mem_union_right _ hvD)) i).mp hA⟩
        · rintro (⟨hv,h⟩|⟨hv,h⟩)
          · exact ⟨Or.inr (Or.inl hv),(hbase v (mem_insert_of_mem (mem_union_left _ hv)) i).mpr h⟩
          · exact ⟨Or.inr (Or.inr hv),(hbase v (mem_insert_of_mem (mem_union_right _ hv)) i).mpr h⟩
      have h:=hsize0 i
      rw [heq] at h
      exact h
  have hEcover:∀ x∉W,∃ i,x∈E i := by
    intro x hx
    by_cases he:x=b
    · exact ⟨none,by simp [E,he]⟩
    · have hx0:x∉W0:=fun h=> (mem_insert.mp h).elim he hx
      obtain ⟨i,hi⟩:=hpart x hx0
      exact ⟨some i,hi⟩
  have hQE:∀ v∈W,∀ i,∀ x∈E i,Q v x↔(if i=none then v∈D∨base v=none else base v=i) := by
    intro v hv i x hx
    cases i with
    | none =>
      have h:x=b:=mem_singleton.mp hx
      subst x
      simpa using (hHubQ v).trans (hHubN v hv)
    | some i =>
      simpa using (hQE0 v (hWW0 hv) i x hx).trans (hbase v (hWW0 hv) i)
  refine ⟨hE,hEdis,hsize,?_,?_⟩
  · intro v hv
    have hvW:v∈W:=mem_union_left _ hv
    have hvD:v∉D:=fun h=>Finset.disjoint_left.mp hSD hv h
    have hQE':∀ i x,x∈E i→(Q v x↔base v=i) := by
      intro i x hx
      cases i with
      | none => simpa [hvD] using hQE v hvW none x hx
      | some i => simpa [hvD] using hQE v hvW (some i) x hx
    ext x
    constructor
    · intro hx
      obtain ⟨hxW,hq⟩:=mem_filter.mp hx
      obtain ⟨i,hi⟩:=hEcover x (mem_sdiff.mp hxW).2
      have he:base v=i:=(hQE' i x hi).mp hq
      rwa [he]
    · intro hx
      exact mem_filter.mpr ⟨hE _ hx,(hQE' _ _ hx).mpr rfl⟩
  · intro z hz i l hil hpair
    have hzW:z∈W:=mem_union_right _ hz
    have hQE':∀ i x,x∈E i→(Q z x↔i∈pair z) := by
      intro i x hx
      cases i with
      | none => simpa [pair,hz] using hQE z hzW none x hx
      | some i => simpa [pair,hz,eq_comm] using hQE z hzW (some i) x hx
    ext x
    constructor
    · intro hx
      obtain ⟨hxW,hq⟩:=mem_filter.mp hx
      obtain ⟨u,hu⟩:=hEcover x (mem_sdiff.mp hxW).2
      have hm:u∈pair z:=(hQE' u x hu).mp hq
      have hm' : u∈({i,l}:Finset (Option I)) := Eq.mp (congrArg (fun B:Finset (Option I)=>u∈B) hpair) hm
      rcases mem_insert.mp hm' with rfl|hm
      · exact mem_union_left _ hu
      · rw [mem_singleton.mp hm] at hu; exact mem_union_right _ hu
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_filter.mpr ⟨hE _ hx,(hQE' _ _ hx).mpr (Eq.mpr (congrArg (fun B:Finset (Option I)=>i∈B) hpair) (mem_insert_self _ _))⟩
      · exact mem_filter.mpr ⟨hE _ hx,(hQE' _ _ hx).mpr (Eq.mpr (congrArg (fun B:Finset (Option I)=>l∈B) hpair) (mem_insert_of_mem (mem_singleton_self _)))⟩
#print axioms shapeA_augmented_exterior
theorem shapeA_hub_no {I:Type*} [DecidableEq I] [Fintype I]
    (S D:Finset (Fin n)) (b:Fin n) (base:Fin n→Option I)
    (sup:I→Fin n) (T:I→Finset (Fin n))
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k p r:ℕ}
    (hp:3≤p) (hr:p≤r) (hr':r≤2*p-3) (hk:k+2=4*p+r) (hD:D.card=p)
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
    (he:(insideEdges A (S∪D)).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r)) :
    False := by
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
  exact shapeB_regular_support_no S D univ base pair E A Q (mem_univ a) (mem_univ c) hac hp hr hr' hk hb hSD hD
    (fun _ _=>mem_univ _) hpair hB hmax hs hl hAQ (fun v _ u _=>hcover v u) (fun v _ u _=>hQsym v u) (fun v _=>hQloop v)
    hE hEdis hsize (fun v _=>hQdeg v) hES hED hdeg he
#print axioms shapeA_hub_no
end WindowStructure
