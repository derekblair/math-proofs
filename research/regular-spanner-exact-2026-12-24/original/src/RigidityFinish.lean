import RigidityGood
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem good_vertex_zero_slack
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (x v:Fin n) {k ex:ℕ}
    (hx:x∈U) (hUW:U⊆W) (hpos:∀ x∈U,1≤h x)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W) (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hex:(∑ y∈W,h y)≤2*ex) (hsmall:2*ex≤k-3) (hk:5≤k) :
    let N:=nbr A x∩W
    let R:=W\insert x N
    let P:=N∩U
    let F:=fun y:Fin n=>nbr A y∩R
    let V:=R.filter (Q x)
    v∈P→(nbr A v∩N)=∅→(∀ z∈F v,h z=0)→
    (∑ y∈W,h y)=2*ex ∧ P.card=1 ∧
    (∑ y∈N,(F y).card)=V.card ∧
    ∃ z∈F v,z∉U∧z∈W∧h z=0∧A x z=false := by
  let N:=nbr A x∩W
  let R:=W\insert x N
  let P:=N∩U
  let F:=fun y:Fin n=>nbr A y∩R
  let V:=R.filter (Q x)
  change v∈P→(nbr A v∩N)=∅→(∀ z∈F v,h z=0)→
    (∑ y∈W,h y)=2*ex ∧ P.card=1 ∧
    (∑ y∈N,(F y).card)=V.card ∧
    ∃ z∈F v,z∉U∧z∈W∧h z=0∧A x z=false
  intro hvP hvN0 hzero
  have hvU:v∈U:=(mem_inter.mp hvP).2
  have hvW:=hUW hvU
  have hxW:=hUW hx
  have hvN:v∈N:=(mem_inter.mp hvP).1
  have hAxv:A x v=true:=(mem_filter.mp (mem_inter.mp hvN).1).2
  have hvx:A v x=true:=by rwa [hs]
  have hxNv:x∈nbr A v∩W:=by simp [nbr,hvx,hxW]
  have hxN:x∉N:=by simp [N,nbr,hl]
  have hvne:v≠x:=fun he=>hxN (he ▸ hvN)
  have hVpart:nbr A v∩W=insert x (F v):=by
    ext y
    constructor
    · intro hy
      by_cases he:y=x
      · simp [he]
      · have hyN:y∉N:=fun h=>by have hh:y∈nbr A v∩N:=mem_inter.mpr ⟨(mem_inter.mp hy).1,h⟩; rw [hvN0] at hh; simp at hh
        exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_sdiff.mpr ⟨(mem_inter.mp hy).2,by simp [he,hyN]⟩⟩)
    · intro hy
      rcases mem_insert.mp hy with he|hy
      · exact he ▸ hxNv
      · exact mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_sdiff.mp (mem_inter.mp hy).2).1⟩
  have hFt:∀ z∈F v,z∉U∧nbr A z∩W={v}:=by
    intro z hz
    have h0:=hzero z hz
    have hzU:z∉U:=fun h=>by have hh:=hpos z h; omega
    have hzW: z∈W:=(mem_sdiff.mp (mem_inter.mp hz).2).1
    have hc:=hdeg z hzW
    simp [indicator,hzU,h0] at hc
    have hvZ:v∈nbr A z∩W:=mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hs]; exact (mem_filter.mp (mem_inter.mp hz).1).2⟩,hvW⟩
    exact ⟨hzU,(eq_of_subset_of_card_le (singleton_subset_iff.mpr hvZ) (by rw [card_singleton]; omega)).symm⟩
  have hQsub:univ.filter (Q v)⊆(nbr A v∩W)∪(N.erase v):=by
    intro y hy
    have hq:Q v y:=(mem_filter.mp hy).2
    have hyW:=hQW v hvU y hq
    have hyv:y≠v:=fun he=>hQloop v (he ▸ hq)
    rcases hQnear v hvU y hq with he|he|⟨z,hzW,hvz,hzy⟩
    · exact (hyv he.symm).elim
    · exact mem_union_left _ (by simp [nbr,he,hyW])
    · have hzN:z∈nbr A v∩W:=by simp [nbr,hvz,hzW]
      rw [hVpart,mem_insert] at hzN
      rcases hzN with he|hzF
      · subst z
        exact mem_union_right _ (mem_erase.mpr ⟨hyv,by simp [N,nbr,hzy,hyW]⟩)
      · have hh:= (hFt z hzF).2
        have hym:y∈nbr A z∩W:=by simp [nbr,hzy,hyW]
        rw [hh] at hym
        exact (hyv (mem_singleton.mp hym)).elim
  have hcount:=card_le_card hQsub
  rw [hQdeg] at hcount
  have hsum:=card_union_le (s:=nbr A v∩W) (t:=N.erase v)
  rw [card_erase_of_mem hvN] at hsum
  have hxd:=hdeg x hxW
  have hvd:=hdeg v hvW
  simp [indicator,hx] at hxd
  simp [indicator,hvU] at hvd
  change N.card=h x+2 at hxd
  have hpair:k≤h x+h v+3:=by omega
  have hPsub:insert x P⊆W:=by
    intro y hy
    rcases mem_insert.mp hy with he|hy
    · exact he ▸ hxW
    · exact hUW (mem_inter.mp hy).2
  have hxP:x∉P:=fun he=>hxN (mem_inter.mp he).1
  have hsumP:=sum_le_sum_of_subset_of_nonneg hPsub (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_insert hxP] at hsumP
  have hPrest:∀ y∈P.erase v,1≤h y:=fun y hy=>hpos y (mem_inter.mp (mem_erase.mp hy).2).2
  have hpSum:=sum_le_sum hPrest
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hvP] at hpSum
  change P.card-1≤∑ y∈P.erase v,h y at hpSum
  have hpEq:=sum_erase_add P h hvP
  have hPpos:1≤P.card:=card_pos.mpr ⟨v,hvP⟩
  have hP1:P.card=1:=by omega
  have hTeq:(∑ y∈W,h y)=2*ex:=by omega
  have hh:=rigidity_local_slack A Q W U h x hxW hx hs hl hAQ (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx) hdeg hex hsmall hk
  change V⊆N.biUnion F ∧ (∑ y∈R,h y)+(∑ y∈N,(nbr A y∩N).card)+((∑ y∈N,(F y).card)-V.card)+1≤P.card at hh
  have hVle:= (card_le_card hh.1).trans card_biUnion_le
  have heq:(∑ y∈N,(F y).card)=V.card:=by have hh2:=hh.2; omega
  have hxF:x∉F v:=fun he=>(mem_sdiff.mp (mem_inter.mp he).2).2 (mem_insert_self _ _)
  rw [hVpart,card_insert_of_notMem hxF] at hvd
  have hFne:(F v).Nonempty:=by have hp:=hpos v hvU; exact card_pos.mp (by omega)
  obtain ⟨z,hz⟩:=hFne
  refine ⟨hTeq,hP1,heq,z,hz,(hFt z hz).1,(mem_sdiff.mp (mem_inter.mp hz).2).1,hzero z hz,?_⟩
  have hzR:z∈R:=(mem_inter.mp hz).2
  have hzN:z∉N:=fun hh=>(mem_sdiff.mp hzR).2 (mem_insert_of_mem hh)
  by_contra! hh
  have hAxz:A x z=true:=by cases h':A x z <;> simp_all
  exact hzN (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hAxz⟩,(mem_sdiff.mp hzR).1⟩)
#print axioms good_vertex_zero_slack
end ShapeReduction
