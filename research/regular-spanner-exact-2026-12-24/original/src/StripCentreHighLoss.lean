
import StripCentreActualA
open Finset GraphClassRows Classical
namespace WindowStructure
variable {n : ℕ}
noncomputable def pairCount (P : Fin n→Fin n→Prop) (S T : Finset (Fin n)) : ℕ :=
  ∑ v∈S,(T.filter (P v)).card

theorem pairCount_symm {P : Fin n→Fin n→Prop} (hs : ∀ x y,P x y↔P y x) (S T : Finset (Fin n)) :
    pairCount P S T=pairCount P T S := by
  classical
  unfold pairCount
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  rw [hs w v]

theorem pairCount_cap (P : Fin n→Fin n→Prop) (S T : Finset (Fin n)) :
    pairCount P S T≤S.card*T.card := by
  classical
  unfold pairCount
  calc
    _≤∑ _v∈S,T.card := sum_le_sum (fun v hv=>card_le_card (filter_subset _ _))
    _=S.card*T.card := by simp

theorem pairCount_loopless {P : Fin n→Fin n→Prop} (hl : ∀ x,¬P x x) (S : Finset (Fin n)) :
    pairCount P S S≤S.card*(S.card-1) := by
  classical
  unfold pairCount
  calc
    _≤∑ _v∈S,(S.card-1) := by
      apply sum_le_sum
      intro v hv
      have hsub : S.filter (P v)⊆S.erase v := by
        intro w hw
        obtain ⟨hwS,hP⟩:=mem_filter.mp hw
        refine mem_erase.mpr ⟨?_,hwS⟩
        intro h; subst w; exact hl v hP
      exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)
    _=S.card*(S.card-1) := by simp

theorem centre_closed_near {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z v y : Fin n}
    (hs : ∀ x y,A x y=A y x) (hz : z∈W)
    (hv : v∈closedNbrW A W z) (hy : y∈closedNbrW A W z) : stripNear A W v y := by
  obtain ⟨hvW,hvA⟩:=mem_filter.mp hv
  obtain ⟨hyW,hyA⟩:=mem_filter.mp hy
  rcases hvA with rfl|h1 <;> rcases hyA with rfl|h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inl (by rw [hs]; exact h1))
  · exact Or.inr (Or.inr ⟨z,hz,by rw [hs]; exact h1,h2⟩)

theorem centre_near_exact {A : Fin n→Fin n→Bool} {W O : Finset (Fin n)} {z v : Fin n}
    (hs : ∀ x y,A x y=A y x) (hz : z∈W)
    (hv : v∈closedNbrW A W z) :
    let N:=closedNbrW A W z
    (nearOpposite A W O v).card=(O∩N).card+((O\N).filter (stripNear A W v)).card := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let F:=(O\N).filter (stripNear A W v)
  have he : nearOpposite A W O v=(O∩N)∪F := by
    ext y
    simp only [nearOpposite,F,mem_filter,mem_inter,mem_union,mem_sdiff]
    constructor
    · intro h
      by_cases hy : y∈N
      · exact Or.inl ⟨h.1,hy⟩
      · exact Or.inr ⟨⟨h.1,hy⟩,h.2⟩
    · intro h
      rcases h with h|h
      · exact ⟨h.1,centre_closed_near hs hz hv h.2⟩
      · exact ⟨h.1.1,h.2⟩
  have hd : Disjoint (O∩N) F := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact (mem_sdiff.mp (mem_filter.mp hy').1).2 (mem_inter.mp hy).2
  rw [he,card_union_of_disjoint hd]

theorem centre_allowed_outside {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {z : Fin n}
    (hdis : ∀ x y,A x y=true → B x y=false) (hlB : ∀ x,B x x=false) :
    stripAllowedSet A B W X R z⊆W\closedNbrW A W z := by
  classical
  intro v hv
  obtain ⟨hvW,hvP⟩:=mem_filter.mp hv
  refine mem_sdiff.mpr ⟨hvW,?_⟩
  intro hvN
  obtain ⟨_,hN⟩:=mem_filter.mp hvN
  have h:=stripAllowed_nonedge hdis hlB hvP
  rcases hN with h1|h1
  · exact h.2 h1.symm
  · rw [h.1] at h1; contradiction
#print axioms pairCount_symm
#print axioms pairCount_loopless
#print axioms centre_near_exact
#print axioms centre_allowed_outside

theorem centre_loss_c_ge_a_ge {p a c β K A C lz lv ly xz xv xy u v : ℤ}
    (_ha : p≤a) (_hc : c=p+β) (_hβ : 0≤β)
    (hA : 0≤A) (hC : 0≤C) (hlz : 0≤lz) (hlv : 0≤lv) (hly : 0≤ly)
    (hu : 0≤u) (hv : 0≤v)
    (hzEq : xz=β+K+lz)
    (hvEq : xv=(a-1)*β+C+lv)
    (hyEq : xy=c*(a-p)+A+ly)
    (hyCount : xy≤c*(c-1)+xv+v) :
    β+K+max 0 (c*(a-p)-c*(c-1)-(a-1)*β)-C≤lz+lv+ly+xz+u+v := by
  rcases le_total 0 (c*(a-p)-c*(c-1)-(a-1)*β) with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem centre_loss_c_ge_a_lt {p a c β K A C lz lv ly xz xv xy u v : ℤ}
    (_ha : a<p) (_hc : c=p+β) (_hβ : 0≤β)
    (_hA : 0≤A) (hC : 0≤C) (hlz : 0≤lz) (hlv : 0≤lv) (_hly : 0≤ly)
    (hxy : 0≤xy) (hu : 0≤u) (hv : 0≤v)
    (hzEq : xz=β+K+lz)
    (hvEq : xv=(a-1)*β+C+lv)
    (hyEq : xy=c*(a-p)+A+ly)
    (hvCount : xv≤(a-1)*(a-2)+xy+u) :
    β+K+c*(p-a)+max 0 ((a-1)*(β-a+2))-A≤lz+lv+ly+xz+u+v := by
  rcases le_total 0 ((a-1)*(β-a+2)) with h|h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem centre_loss_c_lt_a_ge {p a c δ _K A C lz lv ly xz xv xy u v : ℤ}
    (_ha : p≤a) (_hc : c=p-δ) (_hδ : 1≤δ)
    (hlz : 0≤lz) (_hlv : 0≤lv) (hly : 0≤ly)
    (hxz : 0≤xz) (hu : 0≤u) (_hv : 0≤v)
    (hvEq : xv=-(a-1)*δ+C+lv)
    (hyEq : xy=c*(a-p)+A+ly)
    (hyCount : xy≤c*(c-1)+xv+v) :
    c*(a-p)-c*(c-1)+(a-1)*δ+A-C≤lz+lv+ly+xz+u+v := by
  nlinarith
#print axioms centre_loss_c_ge_a_ge
#print axioms centre_loss_c_ge_a_lt
#print axioms centre_loss_c_lt_a_ge


theorem pairCount_source_union {P : Fin n→Fin n→Prop} {S T U : Finset (Fin n)} (hd : Disjoint S T) :
    pairCount P (S∪T) U=pairCount P S U+pairCount P T U := by
  unfold pairCount
  exact sum_union hd

theorem pairCount_target_union {P : Fin n→Fin n→Prop} {S T U : Finset (Fin n)} (hd : Disjoint T U) :
    pairCount P S (T∪U)=pairCount P S T+pairCount P S U := by
  classical
  unfold pairCount
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rw [filter_union,card_union_of_disjoint]
  exact hd.mono (filter_subset _ _) (filter_subset _ _)

theorem pairCount_target_mono {P : Fin n→Fin n→Prop} {S T U : Finset (Fin n)} (h : T⊆U) :
    pairCount P S T≤pairCount P S U := by
  classical
  unfold pairCount
  exact sum_le_sum (fun v hv=>card_le_card (filter_subset_filter _ h))

theorem pairCount_zero {P : Fin n→Fin n→Prop} {S T : Finset (Fin n)} (h : ∀ v∈S,∀ w∈T,¬P v w) :
    pairCount P S T=0 := by
  classical
  unfold pairCount
  apply sum_eq_zero
  intro v hv
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact h v hv w (mem_filter.mp hw).1 (mem_filter.mp hw).2

theorem allowed_endpoint_counts {P : Fin n→Fin n→Prop} {W V Y S Z : Finset (Fin n)}
    (hW : (Z∪V)∪(Y∪S)=W)
    (hZV : Disjoint Z V) (hZY : Disjoint Z Y) (hZS : Disjoint Z S)
    (hVY : Disjoint V Y) (hVS : Disjoint V S) (hYS : Disjoint Y S)
    (hs : ∀ x y,P x y↔P y x) (hl : ∀ x,¬P x x)
    (hz : ∀ v∈Z,∀ w∈Z∪V∪Y,¬P v w) :
    pairCount P Y W≤Y.card*(Y.card-1)+pairCount P V W+pairCount P Y S ∧
    pairCount P V W≤V.card*(V.card-1)+pairCount P Y W+pairCount P V S ∧
    pairCount P Z W+pairCount P V S+pairCount P Y S≤pairCount P S W := by
  classical
  have hd : Disjoint (Z∪V) (Y∪S) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases mem_union.mp hv with h|h <;> rcases mem_union.mp hv' with h'|h'
    · exact Finset.disjoint_left.mp hZY h h'
    · exact Finset.disjoint_left.mp hZS h h'
    · exact Finset.disjoint_left.mp hVY h h'
    · exact Finset.disjoint_left.mp hVS h h'
  have hsplit : ∀ T : Finset (Fin n), pairCount P T W=
    pairCount P T Z+pairCount P T V+pairCount P T Y+pairCount P T S := by
    intro T
    rw [←hW,pairCount_target_union hd,pairCount_target_union hZV,pairCount_target_union hYS]
    omega
  have hzz : pairCount P Z Z=0 := pairCount_zero (fun v hv w hw=>hz v hv w (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hw)))))
  have hzv : pairCount P Z V=0 := pairCount_zero (fun v hv w hw=>hz v hv w (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hw)))))
  have hzy : pairCount P Z Y=0 := pairCount_zero (fun v hv w hw=>hz v hv w (mem_union.mpr (Or.inr hw)))
  have hvz : pairCount P V Z=0 := by rw [pairCount_symm hs,hzv]
  have hyz : pairCount P Y Z=0 := by rw [pairCount_symm hs,hzy]
  have hV : V⊆W := by rw [←hW]; exact subset_trans subset_union_right subset_union_left
  have hY : Y⊆W := by rw [←hW]; exact subset_trans subset_union_left subset_union_right
  have hYV := pairCount_target_mono (P:=P) (S:=Y) hV
  have hVY' := pairCount_target_mono (P:=P) (S:=V) hY
  have hsym := pairCount_symm hs V Y
  have hvv := pairCount_loopless hl V
  have hyy := pairCount_loopless hl Y
  have h1:=hsplit Y
  have h2:=hsplit V
  have h3:=hsplit Z
  have h4:=hsplit S
  have hSZ := pairCount_symm hs S Z
  have hSV := pairCount_symm hs S V
  have hSY := pairCount_symm hs S Y
  exact ⟨by omega,by omega,by omega⟩
#print axioms allowed_endpoint_counts


theorem centre_partition4 {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {z : Fin n}
    (hzW : z∈W) (hzX : z∉X) :
    let N:=closedNbrW A W z
    let Z:Finset (Fin n):={z}
    let V:=(N\X).erase z
    let Y:=N∩X
    let S:=W\N
    (Z∪V)∪(Y∪S)=W ∧ Disjoint Z V ∧ Disjoint Z Y ∧ Disjoint Z S ∧
      Disjoint V Y ∧ Disjoint V S ∧ Disjoint Y S := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let Z:Finset (Fin n):={z}
  let V:=(N\X).erase z
  let Y:=N∩X
  let S:=W\N
  have hzN : z∈N := mem_filter.mpr ⟨hzW,Or.inl rfl⟩
  have hNW : N⊆W := filter_subset _ _
  have hW : (Z∪V)∪(Y∪S)=W := by
    ext v
    simp only [Z,V,Y,S,mem_union,mem_singleton,mem_erase,mem_sdiff,mem_inter]
    constructor
    · intro h
      rcases h with (h|h)|(h|h)
      · subst v; exact hzW
      · exact hNW h.2.1
      · exact hNW h.1
      · exact h.1
    · intro hv
      by_cases hvz : v=z
      · exact Or.inl (Or.inl hvz)
      · by_cases hvN : v∈N
        · by_cases hvX : v∈X
          · exact Or.inr (Or.inl ⟨hvN,hvX⟩)
          · exact Or.inl (Or.inr ⟨hvz,hvN,hvX⟩)
        · exact Or.inr (Or.inr ⟨hv,hvN⟩)
  refine ⟨hW,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    have hvz : v=z := mem_singleton.mp hv
    exact (mem_erase.mp hv').1 hvz
  · rw [Finset.disjoint_left]
    intro v hv hv'
    have hvz : v=z := mem_singleton.mp hv
    exact hzX (hvz ▸ (mem_inter.mp hv').2)
  · rw [Finset.disjoint_left]
    intro v hv hv'
    have hvz : v=z := mem_singleton.mp hv
    exact (mem_sdiff.mp hv').2 (hvz.symm ▸ hzN)
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp (mem_erase.mp hv).2).2 (mem_inter.mp hv').2
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp hv').2 (mem_sdiff.mp (mem_erase.mp hv).2).1
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp hv').2 (mem_inter.mp hv).1

theorem actual_centre_endpoint_counts {A B : Fin n→Fin n→Bool} {W X R Y : Finset (Fin n)} {z : Fin n}
    (hsA : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hdis : ∀ x y,A x y=true → B x y=false) (hlB : ∀ x,B x x=false)
    (hzW : z∈W) (hzY : z∉Y) :
    let N:=closedNbrW A W z
    let Z:Finset (Fin n):={z}
    let V:=(N\Y).erase z
    let T:=N∩Y
    let S:=W\N
    let P:=stripAllowed A B W X R
    pairCount P T W≤T.card*(T.card-1)+pairCount P V W+pairCount P T S ∧
    pairCount P V W≤V.card*(V.card-1)+pairCount P T W+pairCount P V S ∧
    pairCount P Z W+pairCount P V S+pairCount P T S≤pairCount P S W := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let Z:Finset (Fin n):={z}
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let P:=stripAllowed A B W X R
  obtain ⟨hW,hZV,hZT,hZS,hVT,hVS,hTS⟩:=centre_partition4 (A:=A) hzW hzY
  refine allowed_endpoint_counts hW hZV hZT hZS hVT hVS hTS (stripAllowed_symmetric hsA hsB) (fun v h=>(stripAllowed_nonedge hdis hlB h).2 rfl) ?_
  intro v hv w hw hP
  have hvz : v=z := mem_singleton.mp hv
  subst v
  have hwN : w∈N := by
    rcases mem_union.mp hw with h|h
    · rcases mem_union.mp h with h|h
      · have hwz : w=z := mem_singleton.mp h
        subst w; exact mem_filter.mpr ⟨hzW,Or.inl rfl⟩
      · exact (mem_sdiff.mp (mem_erase.mp h).2).1
    · exact (mem_inter.mp h).1
  have hwW : w∈W := filter_subset _ _ hwN
  have hwS:=centre_allowed_outside hdis hlB (mem_filter.mpr ⟨hwW,hP⟩)
  exact (mem_sdiff.mp hwS).2 hwN

theorem centre_near_sum {A : Fin n→Fin n→Bool} {W O T : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hz : z∈W) (hT : T⊆closedNbrW A W z) :
    let N:=closedNbrW A W z
    ∑ v∈T,(nearOpposite A W O v).card=T.card*(O∩N).card+pairCount (stripNear A W) T (O\N) := by
  classical
  dsimp only
  unfold pairCount
  calc
    _=∑ v∈T,((O∩closedNbrW A W z).card+((O\closedNbrW A W z).filter (stripNear A W v)).card) :=
      sum_congr rfl (fun v hv=>centre_near_exact hs hz (hT hv))
    _=_ := by simp [sum_add_distrib]
#print axioms centre_partition4
#print axioms actual_centre_endpoint_counts
#print axioms centre_near_sum


theorem centre_weight_accounting {A B : Fin n→Fin n→Bool} {W X R T O : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hz : z∈W) (hT : T⊆closedNbrW A W z)
    (hO : ∀ v∈T,(if v∈X then W\X else X)=O) :
    let N:=closedNbrW A W z
    let P:=stripAllowed A B W X R
    (∑ v∈T,stripVertexWeight A B W X R v)+(pairCount P T W:ℤ)=
    ((T.card*(O∩N).card+pairCount (stripNear A W) T (O\N):ℕ):ℤ) := by
  classical
  dsimp only
  have h:=centre_near_sum (O:=O) hs hz hT
  have hpair : (pairCount (stripAllowed A B W X R) T W:ℤ)=∑ v∈T,((W.filter (stripAllowed A B W X R v)).card:ℤ) := by
    unfold pairCount
    push_cast
    rfl
  rw [hpair]
  rw [←sum_add_distrib]
  have he : (∑ v∈T,(stripVertexWeight A B W X R v+((W.filter (stripAllowed A B W X R v)).card:ℤ)))=
      ∑ v∈T,((nearOpposite A W O v).card:ℤ) := by
    apply sum_congr rfl
    intro v hv
    unfold stripVertexWeight stripAllowedSet
    rw [hO v hv]
    omega
  rw [he]
  exact_mod_cast h

theorem centre_deficit_nonneg {weight : Fin n→ℤ} {T W : Finset (Fin n)} {p : ℕ}
    (hT : T⊆W) (hcap : ∀ v∈W,weight v≤p) :
    0≤(p:ℤ)*T.card-∑ v∈T,weight v := by
  have h : ∑ v∈T,weight v≤∑ _v∈T,(p:ℤ) := sum_le_sum (fun v hv=>hcap v (hT hv))
  simp only [sum_const,nsmul_eq_mul] at h
  nlinarith

theorem centre_center_count {A B : Fin n→Fin n→Bool} {W X R Y : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) (hz : z∈W)
    (hO : (if z∈X then W\X else X)=Y) :
    let N:=closedNbrW A W z
    let P:=stripAllowed A B W X R
    stripVertexWeight A B W X R z+(pairCount P {z} W:ℤ)=
      (((Y∩N).card+((Y\N).filter (stripNear A W z)).card:ℕ):ℤ) := by
  classical
  dsimp only
  have hT : ({z}:Finset (Fin n))⊆closedNbrW A W z := by
    intro v hv
    have he : v=z := mem_singleton.mp hv
    subst v
    exact mem_filter.mpr ⟨hz,Or.inl rfl⟩
  have hh:=centre_weight_accounting (B:=B) (R:=R) (T:={z}) (O:=Y) hs hz hT (fun v hv=>by have he:=mem_singleton.mp hv; subst v; exact hO)
  simp [pairCount] at hh ⊢
  exact hh
#print axioms centre_weight_accounting
#print axioms centre_deficit_nonneg
#print axioms centre_center_count


theorem nat_pred_prod_cast (a : ℕ) : ((a*(a-1):ℕ):ℤ)=(a:ℤ)*((a:ℤ)-1) := by
  by_cases h : a=0
  · simp [h]
  · push_cast [Nat.cast_sub (show 1≤a by omega)]
    rfl
set_option maxHeartbeats 2000000 in
theorem centre_high_loss_actual {A B : Fin n→Fin n→Bool} {W X R Y : Finset (Fin n)} {z : Fin n}
    {p : ℕ}
    (hsA : ∀ x y,A x y=A y x) (_hlA : ∀ x,A x x=false)
    (hsB : ∀ x y,B x y=B y x) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hz : z∈W) (hzY : z∉Y) (_hY : Y⊆W)
    (hflip : ∀ v∈W,(if v∈X then W\X else X)=(if v∈Y then W\Y else Y))
    (hcap : ∀ v∈W,stripVertexWeight A B W X R v≤p) :
    let N:=closedNbrW A W z
    let V:=(N\Y).erase z
    let T:=N∩Y
    let S:=W\N
    let a:ℤ:=(N\Y).card
    let c:ℤ:=T.card
    let K:ℤ:=((Y\N).filter (stripNear A W z)).card
    let A0:ℤ:=pairCount (stripNear A W) T ((W\Y)\N)
    let C0:ℤ:=pairCount (stripNear A W) V (Y\N)
    let F:ℤ:=∑ v∈S,((nearOpposite A W (if v∈Y then W\Y else Y) v).card:ℤ)
    let β:=c-p
    let δ:=p-c
    let weight:=stripVertexWeight A B W X R
    (p≤c → p≤a → ∑ v∈W,weight v≤p*(a+c)+F-(β+K+max 0 (c*(a-p)-c*(c-1)-(a-1)*β)-C0)) ∧
    (p≤c → a<p → ∑ v∈W,weight v≤p*(a+c)+F-(β+K+c*(p-a)+max 0 ((a-1)*(β-a+2))-A0)) ∧
    (c<p → p≤a → ∑ v∈W,weight v≤p*(a+c)+F-(c*(a-p)-c*(c-1)+(a-1)*δ+A0-C0)) := by
  classical
  dsimp only
  let N:=closedNbrW A W z
  let Z:Finset (Fin n):={z}
  let V:=(N\Y).erase z
  let T:=N∩Y
  let S:=W\N
  let a:ℤ:=(N\Y).card
  let c:ℤ:=T.card
  let K:ℤ:=((Y\N).filter (stripNear A W z)).card
  let A0:ℤ:=pairCount (stripNear A W) T ((W\Y)\N)
  let C0:ℤ:=pairCount (stripNear A W) V (Y\N)
  let F:ℤ:=∑ v∈S,((nearOpposite A W (if v∈Y then W\Y else Y) v).card:ℤ)
  let P:=stripAllowed A B W X R
  let weight:=stripVertexWeight A B W X R
  let xz:ℤ:=pairCount P Z W
  let xv:ℤ:=pairCount P V W
  let xy:ℤ:=pairCount P T W
  let xs:ℤ:=pairCount P S W
  let u:ℤ:=pairCount P V S
  let v:ℤ:=pairCount P T S
  let lz:ℤ:=p-weight z
  let lv:ℤ:=p*(a-1)-∑ w∈V,weight w
  let ly:ℤ:=p*c-∑ w∈T,weight w
  have hN : N⊆W := filter_subset _ _
  have hzN : z∈N := mem_filter.mpr ⟨hz,Or.inl rfl⟩
  have hzNY : z∈N\Y := mem_sdiff.mpr ⟨hzN,hzY⟩
  have hV : V⊆N := subset_trans (erase_subset _ _) sdiff_subset
  have hT : T⊆N := inter_subset_left
  have hVW:=subset_trans hV hN
  have hTW:=subset_trans hT hN
  have hS : S⊆W := sdiff_subset
  have hVcard : (V.card:ℤ)=a-1 := by
    have hpos : 1≤(N\Y).card := card_pos.mpr ⟨z,hzNY⟩
    dsimp [V,a]; rw [card_erase_of_mem hzNY,Nat.cast_sub hpos]; norm_num
  have hNc : (Y∩N).card=T.card := by rw [inter_comm]
  have hNa : ((W\Y)∩N).card=(N\Y).card := by
    congr 1
    ext w
    simp only [mem_sdiff,mem_inter]
    constructor
    · tauto
    · intro h; exact ⟨⟨hN h.1,h.2⟩,h.1⟩
  have hzO : (if z∈X then W\X else X)=Y := by rw [hflip z hz,ite_eq_right hzY]
  have hVO : ∀ w∈V,(if w∈X then W\X else X)=Y := by
    intro w hw
    rw [hflip w (hVW hw),ite_eq_right (mem_sdiff.mp (mem_erase.mp hw).2).2]
  have hTO : ∀ w∈T,(if w∈X then W\X else X)=W\Y := by
    intro w hw
    rw [hflip w (hTW hw),ite_eq_left (mem_inter.mp hw).2]
  have hzEq:=centre_center_count (B:=B) (R:=R) hsA hz hzO
  change weight z+xz=(((Y∩N).card+((Y\N).filter (stripNear A W z)).card:ℕ):ℤ) at hzEq
  rw [hNc] at hzEq
  push_cast at hzEq
  change weight z+xz=c+K at hzEq
  have hvEq:=centre_weight_accounting (B:=B) (R:=R) hsA hz hV hVO
  change (∑ w∈V,weight w)+xv=((V.card*(Y∩N).card+pairCount (stripNear A W) V (Y\N):ℕ):ℤ) at hvEq
  rw [hNc] at hvEq
  push_cast at hvEq
  rw [hVcard] at hvEq
  change (∑ w∈V,weight w)+xv=(a-1)*c+C0 at hvEq
  have hyEq:=centre_weight_accounting (B:=B) (R:=R) hsA hz hT hTO
  change (∑ w∈T,weight w)+xy=((T.card*((W\Y)∩N).card+pairCount (stripNear A W) T ((W\Y)\N):ℕ):ℤ) at hyEq
  rw [hNa] at hyEq
  push_cast at hyEq
  change (∑ w∈T,weight w)+xy=c*a+A0 at hyEq
  have hlz : 0≤lz := by
    have hh:=hcap z hz
    change weight z≤(p:ℤ) at hh
    dsimp [lz]
    omega
  have hlv:=centre_deficit_nonneg hVW hcap
  rw [hVcard] at hlv
  change 0≤lv at hlv
  have hly:=centre_deficit_nonneg hTW hcap
  change 0≤ly at hly
  have hC:0≤C0 := by dsimp [C0]; positivity
  have hA:0≤A0 := by dsimp [A0]; positivity
  have hxy:0≤xy := by dsimp [xy]; positivity
  have hxz:0≤xz := by dsimp [xz]; positivity
  have hu:0≤u := by dsimp [u]; positivity
  have hv:0≤v := by dsimp [v]; positivity
  obtain ⟨hYC,hVC,hSC⟩:=actual_centre_endpoint_counts (X:=X) (R:=R) hsA hsB hdis hlB hz hzY
  change pairCount P T W≤T.card*(T.card-1)+pairCount P V W+pairCount P T S at hYC
  change pairCount P V W≤V.card*(V.card-1)+pairCount P T W+pairCount P V S at hVC
  change pairCount P Z W+pairCount P V S+pairCount P T S≤pairCount P S W at hSC
  have hYC' : xy≤c*(c-1)+xv+v := by
    have h := (show (pairCount P T W:ℤ)≤((T.card*(T.card-1)+pairCount P V W+pairCount P T S:ℕ):ℤ) by exact_mod_cast hYC)
    push_cast at h
    rw [←Nat.cast_mul,nat_pred_prod_cast] at h
    exact h
  have hVC' : xv≤(a-1)*(a-2)+xy+u := by
    have h := (show (pairCount P V W:ℤ)≤((V.card*(V.card-1)+pairCount P T W+pairCount P V S:ℕ):ℤ) by exact_mod_cast hVC)
    push_cast at h
    rw [←Nat.cast_mul,nat_pred_prod_cast,hVcard] at h
    ring_nf at h ⊢
    exact h
  have hSC' : xz+u+v≤xs := by
    change (pairCount P Z W:ℤ)+pairCount P V S+pairCount P T S≤(pairCount P S W:ℤ)
    exact_mod_cast hSC
  have hfar : (∑ w∈S,weight w)+xs=F := by
    have hx : xs=∑ w∈S,((stripAllowedSet A B W X R w).card:ℤ) := by
      dsimp [xs,pairCount,P,stripAllowedSet]
      push_cast
      rfl
    rw [hx,←sum_add_distrib]
    dsimp [F]
    apply sum_congr rfl
    intro w hw
    unfold weight stripVertexWeight
    rw [hflip w (hS hw)]
    omega
  obtain ⟨hW,hZV,hZT,hZS,hVT,hVS,hTS⟩:=centre_partition4 (A:=A) hz hzY
  have hUV : Disjoint (Z∪V) (T∪S) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    rcases mem_union.mp hw with h|h <;> rcases mem_union.mp hw' with h'|h'
    · exact Finset.disjoint_left.mp hZT h h'
    · exact Finset.disjoint_left.mp hZS h h'
    · exact Finset.disjoint_left.mp hVT h h'
    · exact Finset.disjoint_left.mp hVS h h'
  have hsum : (∑ w∈W,weight w)=weight z+(∑ w∈V,weight w)+(∑ w∈T,weight w)+(∑ w∈S,weight w) := by
    rw [←hW,sum_union hUV,sum_union hZV,sum_union hTS]
    simp
    ring
  have htot : ∑ w∈W,weight w≤p*(a+c)+F-(lz+lv+ly+xz+u+v) := by
    dsimp [lz,lv,ly]
    nlinarith only [hsum,hfar,hSC']
  have hzEq' : xz=c-p+K+lz := by dsimp [lz]; linarith only [hzEq]
  have hvEq' : xv=(a-1)*(c-p)+C0+lv := by dsimp [lv]; nlinarith only [hvEq]
  have hvEq'' : xv=-(a-1)*(p-c)+C0+lv := by dsimp [lv]; nlinarith only [hvEq]
  have hyEq' : xy=c*(a-p)+A0+ly := by dsimp [ly]; nlinarith only [hyEq]
  change ((p:ℤ)≤c → (p:ℤ)≤a → ∑ w∈W,weight w≤p*(a+c)+F-(c-p+K+max 0 (c*(a-p)-c*(c-1)-(a-1)*(c-p))-C0)) ∧
    ((p:ℤ)≤c → a<p → ∑ w∈W,weight w≤p*(a+c)+F-(c-p+K+c*(p-a)+max 0 ((a-1)*(c-p-a+2))-A0)) ∧
    (c<p → (p:ℤ)≤a → ∑ w∈W,weight w≤p*(a+c)+F-(c*(a-p)-c*(c-1)+(a-1)*(p-c)+A0-C0))
  refine ⟨?_,?_,?_⟩
  · intro hc ha
    have h1:=centre_loss_c_ge_a_ge (p:=p) (a:=a) (c:=c) (β:=c-p) (K:=K) (A:=A0) (C:=C0) ha (by ring) (by omega) hA hC hlz hlv hly hu hv hzEq' hvEq' hyEq' hYC'
    exact le_trans htot (by linarith)
  · intro hc ha
    have h1:=centre_loss_c_ge_a_lt (p:=p) (a:=a) (c:=c) (β:=c-p) (K:=K) (A:=A0) (C:=C0) ha (by ring) (by omega) hA hC hlz hlv hly hxy hu hv hzEq' hvEq' hyEq' hVC'
    exact le_trans htot (by linarith)
  · intro hc ha
    have h1:=centre_loss_c_lt_a_ge (p:=p) (a:=a) (c:=c) (δ:=p-c) (_K:=K) (A:=A0) (C:=C0) ha (by ring) (by omega) hlz hlv hly hxz hu hv hvEq'' hyEq' hYC'
    exact le_trans htot (by linarith)
#print axioms centre_high_loss_actual

end WindowStructure
