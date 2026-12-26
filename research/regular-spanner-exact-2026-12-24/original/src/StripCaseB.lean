
import WindowStripFrame
open Finset GraphClassRows
namespace WindowStructure
open Classical
variable {n : ℕ}

noncomputable def closedNbrW (A : Fin n→Fin n→Bool) (W : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact W.filter fun y=>y=v ∨ A v y=true

noncomputable def pairCentres (A : Fin n→Fin n→Bool) (W : Finset (Fin n)) (x y : Fin n) : Finset (Fin n) := by
  classical
  exact W.filter fun z=>x∈closedNbrW A W z ∧ y∈closedNbrW A W z

theorem pairCentres_lower {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {x y : Fin n}
    (hs : ∀ x y,A x y=A y x) (hx : x∈W) (hy : y∈W) (hne : x≠y) :
    (if stripNear A W x y then 1 else 0)+(if A x y=true then 1 else 0)≤(pairCentres A W x y).card := by
  classical
  by_cases he : A x y=true
  · have hnear : stripNear A W x y := Or.inr (Or.inl he)
    rw [ite_eq_left hnear,ite_eq_left he]
    have hxC : x∈pairCentres A W x y := by
      simp [pairCentres,closedNbrW,hx,hy,he]
    have hyx : A y x=true := by rw [hs y x]; exact he
    have hyC : y∈pairCentres A W x y := by
      simp [pairCentres,closedNbrW,hx,hy,hyx]
    have hsub : ({x,y}:Finset (Fin n))⊆pairCentres A W x y := by
      intro z hz
      rcases mem_insert.mp hz with h|h
      · subst z; exact hxC
      · have h' := mem_singleton.mp h
        subst z; exact hyC
    have hc:=card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne]),card_singleton] at hc
    exact hc
  · rw [ite_eq_right he,Nat.add_zero]
    by_cases hn : stripNear A W x y
    · rw [ite_eq_left hn]
      rcases hn with h|h|⟨z,hz,hxz,hzy⟩
      · exact (hne h).elim
      · exact (he h).elim
      · have hzx : A z x=true := by rw [hs z x]; exact hxz
        exact card_pos.mpr ⟨z,by simp [pairCentres,closedNbrW,hz,hx,hy,hzx,hzy]⟩
    · rw [ite_eq_right hn]
      exact Nat.zero_le _
#print axioms pairCentres_lower

theorem pairCentres_sum {A : Fin n→Fin n→Bool} {W X Y : Finset (Fin n)} :
    (∑ x∈X,∑ y∈Y,(pairCentres A W x y).card)=
    ∑ z∈W,((X∩closedNbrW A W z).card*(Y∩closedNbrW A W z).card) := by
  classical
  let Z:=fun z=>closedNbrW A W z
  have he : ∀ x y,(pairCentres A W x y).card=∑ z∈W,((if x∈Z z then 1 else 0)*(if y∈Z z then 1 else 0):ℕ) := by
    intro x y
    rw [pairCentres,card_filter]
    apply sum_congr rfl
    intro z hz
    change (if x∈Z z ∧ y∈Z z then 1 else 0)=(if x∈Z z then 1 else 0)*(if y∈Z z then 1 else 0)
    by_cases hx : x∈Z z <;> by_cases hy : y∈Z z <;> simp [hx,hy]
  simp only [he]
  conv_lhs =>
    arg 2
    intro x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  calc
    _=(∑ x∈X,(if x∈Z z then 1 else 0:ℕ))*(∑ y∈Y,(if y∈Z z then 1 else 0:ℕ)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [mul_sum]
    _=_ := by
      rw [←card_filter,←card_filter]
      congr 1

theorem pair_near_edge_count {A : Fin n→Fin n→Bool} {W X Y : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hx : X⊆W) (hy : Y⊆W) (hd : Disjoint X Y) :
    (∑ x∈X,∑ y∈Y,((if stripNear A W x y then 1 else 0)+(if A x y=true then 1 else 0):ℕ))≤
    ∑ z∈W,((X∩closedNbrW A W z).card*(Y∩closedNbrW A W z).card) := by
  classical
  rw [←pairCentres_sum]
  apply sum_le_sum
  intro x hX
  apply sum_le_sum
  intro y hY
  have hn : x≠y := fun h=>Finset.disjoint_left.mp hd (h ▸ hX) hY
  exact pairCentres_lower hs (hx hX) (hy hY) hn
#print axioms pairCentres_sum
#print axioms pair_near_edge_count


noncomputable def oppositeSet (W X : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact if v∈X then W\X else X

theorem opposite_sum_twice {W X : Finset (Fin n)} (hX : X⊆W) (P : Fin n→Fin n→Prop)
    (hs : ∀ x y,P x y ↔ P y x) :
    (∑ v∈W,((oppositeSet W X v).filter (P v)).card)=2*(∑ x∈X,∑ y∈W\X,(if P x y then 1 else 0)) := by
  classical
  let Y:=W\X
  have hdis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hy).2 hx
  have hW : X∪Y=W := union_sdiff_of_subset hX
  have hsplit : (∑ v∈W,((oppositeSet W X v).filter (P v)).card)=
      (∑ v∈X,((oppositeSet W X v).filter (P v)).card)+(∑ v∈Y,((oppositeSet W X v).filter (P v)).card) := by
    rw [←sum_union hdis,hW]
  rw [hsplit]
  have h1 : (∑ v∈X,((oppositeSet W X v).filter (P v)).card)=∑ x∈X,∑ y∈Y,(if P x y then 1 else 0) := by
    apply sum_congr rfl
    intro v hv
    simp only [oppositeSet,ite_eq_left hv,card_filter,Y]
  have h2 : (∑ v∈Y,((oppositeSet W X v).filter (P v)).card)=∑ x∈X,∑ y∈Y,(if P x y then 1 else 0) := by
    calc
      _=∑ y∈Y,∑ x∈X,(if P y x then 1 else 0) := by
        apply sum_congr rfl
        intro v hv
        simp only [oppositeSet,ite_eq_right (mem_sdiff.mp hv).2,card_filter]
      _=∑ x∈X,∑ y∈Y,(if P x y then 1 else 0) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro y hy
        rw [hs y x]
  rw [h1,h2]
  dsimp [Y]
  omega
#print axioms opposite_sum_twice


noncomputable def degreeW (A : Fin n→Fin n→Bool) (W : Finset (Fin n)) (v : Fin n) : ℕ :=
    (nbr A v∩W).card
noncomputable def oppositeDegree (A : Fin n→Fin n→Bool) (W X : Finset (Fin n)) (v : Fin n) : ℕ :=
    (nbr A v∩oppositeSet W X v).card

theorem closedNbrW_card {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {v : Fin n}
    (hv : v∈W) (hl : ∀ x,A x x=false) :
    (closedNbrW A W v).card=degreeW A W v+1 := by
  classical
  have he : closedNbrW A W v=insert v (nbr A v∩W) := by
    ext y
    simp only [closedNbrW,mem_filter,mem_insert,mem_inter,nbr,mem_univ,true_and]
    constructor
    · intro ⟨hy,h⟩
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h,hy⟩
    · intro h
      rcases h with h|h
      · subst y; exact ⟨hv,Or.inl rfl⟩
      · exact ⟨h.2,Or.inr h.1⟩
  rw [he,card_insert_of_notMem]
  · rfl
  · simp [nbr,hl]

theorem centre_product_formula {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {v : Fin n}
    (hX : X⊆W) (hv : v∈W) (hl : ∀ x,A x x=false) :
    let d:=degreeW A W v
    let o:=oppositeDegree A W X v
    o≤d ∧ (X∩closedNbrW A W v).card*((W\X)∩closedNbrW A W v).card=o*(d+1-o) := by
  classical
  dsimp only
  let Y:=W\X
  let C:=closedNbrW A W v
  have hC : C⊆W := filter_subset _ _
  have hdis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hy).2 hx
  have hW : X∪Y=W := union_sdiff_of_subset hX
  have hsplit : (X∩C).card+(Y∩C).card=C.card := by
    have hd : Disjoint (X∩C) (Y∩C) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact Finset.disjoint_left.mp hdis (mem_inter.mp hx).1 (mem_inter.mp hy).1
    rw [←card_union_of_disjoint hd,←union_inter_distrib_right,hW,inter_eq_right.mpr hC]
  rw [closedNbrW_card hv hl] at hsplit
  have hopen : ∀ S : Finset (Fin n),S⊆W → v∉S → (S∩C).card=(nbr A v∩S).card := by
    intro S hS hnv
    congr 1
    ext x
    simp only [C,closedNbrW,mem_inter,mem_filter,nbr,mem_univ,true_and]
    constructor
    · intro ⟨hxS,_,hh⟩
      rcases hh with hxv|hax
      · subst x; exact (hnv hxS).elim
      · exact ⟨hax,hxS⟩
    · intro ⟨hax,hxS⟩
      exact ⟨hxS,hS hxS,Or.inr hax⟩
  have hY : Y⊆W := sdiff_subset
  by_cases hvX : v∈X
  · have hvY : v∉Y := fun h=>Finset.disjoint_left.mp hdis hvX h
    have he:=hopen Y hY hvY
    have ho : oppositeDegree A W X v=(Y∩C).card := by rw [oppositeDegree,oppositeSet,ite_eq_left hvX,he]
    have hsub : nbr A v∩Y⊆nbr A v∩W := fun x hx=>mem_inter.mpr ⟨(mem_inter.mp hx).1,hY (mem_inter.mp hx).2⟩
    have hle : (Y∩C).card≤degreeW A W v := by rw [he]; exact card_le_card hsub
    rw [ho]
    change (Y∩C).card≤degreeW A W v ∧ (X∩C).card*(Y∩C).card=(Y∩C).card*(degreeW A W v+1-(Y∩C).card)
    have hh : (X∩C).card=degreeW A W v+1-(Y∩C).card := by omega
    exact ⟨hle,by rw [←hh,Nat.mul_comm]⟩
  · have he:=hopen X hX hvX
    have ho : oppositeDegree A W X v=(X∩C).card := by rw [oppositeDegree,oppositeSet,ite_eq_right hvX,he]
    have hsub : nbr A v∩X⊆nbr A v∩W := fun x hx=>mem_inter.mpr ⟨(mem_inter.mp hx).1,hX (mem_inter.mp hx).2⟩
    have hle : (X∩C).card≤degreeW A W v := by rw [he]; exact card_le_card hsub
    rw [ho]
    change (X∩C).card≤degreeW A W v ∧ (X∩C).card*(Y∩C).card=(X∩C).card*(degreeW A W v+1-(X∩C).card)
    have hh : (Y∩C).card=degreeW A W v+1-(X∩C).card := by omega
    exact ⟨hle,by rw [←hh]⟩
#print axioms closedNbrW_card
#print axioms centre_product_formula


theorem centre_numeric (d o : ℕ) (ho : o≤d) :
    4*(o*(d+1-o))≤d*(d+1)+2*o := by
  have h : (0:ℤ)≤((d:ℤ)-2*o)*((d:ℤ)-2*o+1) := by
    by_cases h' : 0≤(d:ℤ)-2*o
    · exact mul_nonneg h' (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  zify [show o≤d+1 by omega]
  nlinarith
#print axioms centre_numeric


theorem strip_lemma4_twice {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)}
    (hX : X⊆W) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) :
    2*(∑ v∈W,(nearOpposite A W (oppositeSet W X v) v).card)≤
      ∑ v∈W,degreeW A W v*(degreeW A W v+1) := by
  classical
  let Y:=W\X
  let N:=∑ x∈X,∑ y∈Y,(if stripNear A W x y then 1 else 0:ℕ)
  let E:=∑ x∈X,∑ y∈Y,(if A x y=true then 1 else 0:ℕ)
  let O:=∑ v∈W,oppositeDegree A W X v
  let D:=∑ v∈W,degreeW A W v*(degreeW A W v+1)
  let C:=∑ v∈W,oppositeDegree A W X v*(degreeW A W v+1-oppositeDegree A W X v)
  have hdis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hy).2 hx
  have hh := pair_near_edge_count hs hX (sdiff_subset : Y⊆W) hdis
  simp only [sum_add_distrib] at hh
  have hc : (∑ v∈W,((X∩closedNbrW A W v).card*(Y∩closedNbrW A W v).card))=C := by
    apply sum_congr rfl
    intro v hv
    exact (centre_product_formula hX hv hl).2
  have hNE : N+E≤C := by
    change N+E≤_ at hh
    rw [hc] at hh
    exact hh
  have hN : (∑ v∈W,(nearOpposite A W (oppositeSet W X v) v).card)=2*N :=
    opposite_sum_twice hX (fun x y=>stripNear A W x y) (fun _ _=>⟨stripNear_symm hs,stripNear_symm hs⟩)
  have hO : O=2*E := by
    have hh := opposite_sum_twice hX (fun x y=>A x y=true) (fun x y=>by rw [hs x y])
    have he : ∀ v,(oppositeSet W X v).filter (fun y=>A v y=true)=nbr A v∩oppositeSet W X v := by
      intro v; ext y; simp [nbr,and_comm]
    calc
      O=∑ v∈W,((oppositeSet W X v).filter (fun y=>A v y=true)).card := by
        apply sum_congr rfl
        intro v hv
        rw [he]; rfl
      _=2*E := by
        convert hh using 3
        · ext y; simp
        · rename_i v hv
          apply sum_congr rfl
          intro y hy
          by_cases h : A v y=true <;> simp [h]
  have hn : ∑ v∈W,4*(oppositeDegree A W X v*(degreeW A W v+1-oppositeDegree A W X v))≤
      ∑ v∈W,(degreeW A W v*(degreeW A W v+1)+2*oppositeDegree A W X v) := by
    apply sum_le_sum
    intro v hv
    exact centre_numeric _ _ (centre_product_formula hX hv hl).1
  rw [←mul_sum,sum_add_distrib,←mul_sum] at hn
  change 4*C≤D+2*O at hn
  rw [hN]
  change 2*(2*N)≤D
  omega
#print axioms strip_lemma4_twice


noncomputable def insideIncident (A : Fin n→Fin n→Bool) (W : Finset (Fin n)) (v : Fin n) : Finset (Fin n×Fin n) :=
    (insideEdges A W).filter fun e=>e.1=v ∨ e.2=v

theorem insideIncident_card {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {v : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hv : v∈W) :
    (insideIncident A W v).card=degreeW A W v := by
  classical
  have he : insideIncident A W v=(nbr A v∩W).image (edgeLabel v) := by
    ext e
    rcases e with ⟨a,b⟩
    simp only [insideIncident,insideEdges,mem_filter,mem_image,edgeSet,mem_univ,true_and,nbr,mem_inter]
    constructor
    · rintro ⟨⟨⟨hab,hG⟩,ha,hb⟩,rfl|rfl⟩
      · exact ⟨b,⟨hG,hb⟩,by simp [edgeLabel,min_eq_left hab.le,max_eq_right hab.le]⟩
      · exact ⟨a,⟨by rw [hs]; exact hG,ha⟩,by simp [edgeLabel,min_eq_right hab.le,max_eq_left hab.le]⟩
    · rintro ⟨y,⟨hAy,hy⟩,heq⟩
      have h := (edgeLabel_mem hs hl v y).2 hAy
      have h' : a<b ∧ A a b=true := by rw [heq] at h; simpa [edgeSet] using h
      rcases le_total v y with hle|hle
      · simp [edgeLabel,min_eq_left hle,max_eq_right hle] at heq
        exact ⟨⟨h',heq.1 ▸ hv,heq.2 ▸ hy⟩,Or.inl heq.1.symm⟩
      · simp [edgeLabel,min_eq_right hle,max_eq_left hle] at heq
        exact ⟨⟨h',heq.1 ▸ hy,heq.2 ▸ hv⟩,Or.inr heq.2.symm⟩
  rw [he,Finset.card_image_of_injOn]
  · rfl
  · intro x _ y _ h
    rcases edgeLabelEq v x v y h with hh|hh
    · exact hh.2
    · exact hh.2.trans hh.1

theorem sum_degreeW {A : Fin n→Fin n→Bool} {W : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) :
    (∑ v∈W,degreeW A W v)=2*(insideEdges A W).card := by
  classical
  let E:=insideEdges A W
  have h1 : (∑ v∈W,degreeW A W v)=∑ v∈W,(insideIncident A W v).card :=
    sum_congr rfl (fun v hv=>(insideIncident_card hs hl hv).symm)
  rw [h1]
  simp only [insideIncident,card_filter]
  rw [sum_comm]
  calc
    _=∑ e∈E,2 := by
      apply sum_congr rfl
      intro e he
      have hh:=(mem_filter.mp he).2
      have hne : e.1≠e.2 := ne_of_lt (mem_filter.mp (mem_filter.mp he).1).2.1
      have hEq : W.filter (fun v=>e.1=v ∨ e.2=v)={e.1,e.2} := by
        ext v
        simp only [mem_filter,mem_insert,mem_singleton]
        constructor
        · intro h; rcases h.2 with h|h <;> first | exact Or.inl h.symm | exact Or.inr h.symm
        · intro h
          rcases h with h|h
          · subst v; exact ⟨hh.1,Or.inl rfl⟩
          · subst v; exact ⟨hh.2,Or.inr rfl⟩
      rw [←card_filter,hEq,card_insert_of_notMem (by simp [hne]),card_singleton]
    _=2*E.card := by simp [Nat.mul_comm]
#print axioms insideIncident_card
#print axioms sum_degreeW


theorem reach_nonzero_degree {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {x y : Fin n}
    (hxy : ReachWithin A W x y) (hne : x≠y) :
    1≤degreeW A W x := by
  classical
  by_contra! h
  have hz : degreeW A W x=0 := by omega
  have he : nbr A x∩W=∅ := card_eq_zero.mp hz
  have hEq : y=x := by
    clear hne
    induction hxy with
    | refl => rfl
    | @tail a c ha hac ih =>
      subst a
      have hc : c∈nbr A x∩W := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hac.2.2⟩,hac.2.1⟩
      rw [he] at hc
      exact (notMem_empty _ hc).elim
  exact hne hEq.symm

theorem mixed_degree_positive {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)}
    (hmix : ∀ v∈W,(∃ y∈X,ReachWithin A W v y) ∧ ∃ z∈W\X,ReachWithin A W v z) :
    ∀ v∈W,1≤degreeW A W v := by
  classical
  intro v hv
  obtain ⟨⟨y,hy,hvy⟩,z,hz,hvz⟩:=hmix v hv
  by_cases h : v∈X
  · have hn : v≠z := fun he=>(mem_sdiff.mp hz).2 (he ▸ h)
    exact reach_nonzero_degree hvz hn
  · have hn : v≠y := fun he=>h (he ▸ hy)
    exact reach_nonzero_degree hvy hn
#print axioms reach_nonzero_degree
#print axioms mixed_degree_positive


def squareBudget (M S : ℕ) : ℕ := (S/M)*M^2+(S%M)^2
theorem squareBudget_step {M S a : ℕ} (hM : 0<M) (ha : a≤M) :
    squareBudget M S+a^2≤squareBudget M (S+a) := by
  let q:=S/M
  let r:=S%M
  have hS : r+M*q=S := Nat.mod_add_div S M
  have hr : r<M := Nat.mod_lt S hM
  have hSdiv : S/M=q := rfl
  have hSmod : S%M=r := rfl
  unfold squareBudget
  rw [hSdiv,hSmod]
  by_cases h : r+a<M
  · have hdiv : (S+a)/M=q := by
      apply Nat.div_eq_of_lt_le
      · nlinarith only [hS]
      · nlinarith only [hS,h]
    have hmod : (S+a)%M=r+a := by
      have hh := Nat.mod_add_div (S+a) M
      rw [hdiv] at hh
      omega
    rw [hdiv,hmod]
    nlinarith
  · have hdiv : (S+a)/M=q+1 := by
      apply Nat.div_eq_of_lt_le
      · nlinarith only [hS,h]
      · nlinarith only [hS,hr,ha]
    have hmod : (S+a)%M=r+a-M := by
      have hh := Nat.mod_add_div (S+a) M
      rw [hdiv] at hh
      have hm:=congrArg (fun x:ℕ=>M*x) (show q+1=q+1 by rfl)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    rw [hdiv,hmod]
    have hrem : r+a-M+M=r+a := by omega
    have hm : (0:ℤ)≤((M:ℤ)-r)*((M:ℤ)-a) := mul_nonneg (by omega) (by omega)
    zify [show M≤r+a by omega]
    nlinarith
theorem sum_sq_budget {ι : Type*} (Q : Finset ι) (M : ℕ) (f : ι→ℕ)
    (hM : 0<M) (hcap : ∀ x∈Q,f x≤M) :
    (∑ x∈Q,(f x)^2)≤squareBudget M (∑ x∈Q,f x) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [squareBudget]
  | @insert x Q hx ih =>
    rw [sum_insert hx,sum_insert hx]
    have hQ := ih (fun y hy=>hcap y (mem_insert.mpr (Or.inr hy)))
    have h:=squareBudget_step (S:=∑ y∈Q,f y) hM (hcap x (mem_insert_self _ _))
    rw [Nat.add_comm (f x)]
    exact le_trans (by omega : (f x)^2+∑ y∈Q,(f y)^2≤squareBudget M (∑ y∈Q,f y)+(f x)^2) h
#print axioms squareBudget_step
#print axioms sum_sq_budget


theorem squareBudget_two {M r : ℕ} (hM : 0<M) (hr : r≤M) :
    squareBudget M (2*M+r)=2*M^2+r^2 := by
  unfold squareBudget
  by_cases h : r=M
  · subst r
    have he : 2*M+M=3*M := by omega
    rw [he,Nat.mul_div_cancel _ hM,Nat.mul_mod_left]
    ring
  · have hlt : r<M := by omega
    have hd : (2*M+r)/M=2 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hm : (2*M+r)%M=r := by
      have h:=Nat.mod_add_div (2*M+r) M
      rw [hd] at h
      omega
    rw [hd,hm]

theorem degree_excess_sums {A : Fin n→Fin n→Bool} {W : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hpos : ∀ v∈W,1≤degreeW A W v) :
    let f:=fun v=>degreeW A W v-1
    (∑ v∈W,f v)+W.card=2*(insideEdges A W).card ∧
    (∑ v∈W,degreeW A W v*(degreeW A W v+1))=
      (∑ v∈W,(f v)^2)+3*(∑ v∈W,f v)+2*W.card := by
  classical
  dsimp only
  have he : ∀ v∈W,degreeW A W v=(degreeW A W v-1)+1 := by
    intro v hv; have h:=hpos v hv; omega
  have hsum := sum_degreeW (A:=A) (W:=W) hs hl
  have hEq : (∑ v∈W,degreeW A W v)=∑ v∈W,((degreeW A W v-1)+1) :=
    sum_congr rfl he
  rw [sum_add_distrib] at hEq
  simp only [sum_const,nsmul_eq_mul,Nat.mul_one] at hEq
  have hpoly : (∑ v∈W,degreeW A W v*(degreeW A W v+1))=
      ∑ v∈W,((degreeW A W v-1)^2+3*(degreeW A W v-1)+2) := by
    apply sum_congr rfl
    intro v hv
    have h := he v hv
    nlinarith
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at hpoly
  simp only [sum_const,nsmul_eq_mul,Nat.mul_comm _ 2] at hpoly
  exact ⟨hEq.symm.trans hsum,hpoly⟩
#print axioms squareBudget_two
#print axioms degree_excess_sums


theorem strip_demand_degree {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {p j : ℕ}
    (hX : X⊆W) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hp : 0<p) (hcap : ∀ v∈W,stripVertexWeight A B W X R v≤p)
    (hdemand : ((p*j:ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W X R v) :
    j≤W.card ∧ 2*p*j≤∑ v∈W,degreeW A W v*(degreeW A W v+1) := by
  classical
  have hcapSum : (∑ v∈W,stripVertexWeight A B W X R v)≤∑ _v∈W,(p:ℤ) := sum_le_sum hcap
  have h1 : ((p*j:ℕ):ℤ)≤((p*W.card:ℕ):ℤ) := by
    have hh:=le_trans hdemand hcapSum
    simpa [Nat.cast_mul,Int.mul_comm] using hh
  have hJ : j≤W.card := Nat.le_of_mul_le_mul_left (by exact_mod_cast h1) hp
  have h2 : (∑ v∈W,stripVertexWeight A B W X R v)≤∑ v∈W,((nearOpposite A W (oppositeSet W X v) v).card:ℤ) := by
    apply sum_le_sum
    intro v hv
    unfold stripVertexWeight
    change ((nearOpposite A W (oppositeSet W X v) v).card:ℤ)-(stripAllowedSet A B W X R v).card≤_
    exact sub_le_self _ (Int.natCast_nonneg _)
  have h3:=le_trans hdemand h2
  rw [←Nat.cast_sum] at h3
  have h4 : p*j≤∑ v∈W,(nearOpposite A W (oppositeSet W X v) v).card := by exact_mod_cast h3
  have h5:=strip_lemma4_twice hX hs hl
  exact ⟨hJ,by rw [Nat.mul_assoc]; exact le_trans (Nat.mul_le_mul_left 2 h4) h5⟩
#print axioms strip_demand_degree


def phi2 (s u k : ℤ) : ℤ :=
    2*s*(u-3)-5*u+9-k*(1+2*u+k)

theorem phi2_nonpos_k {s u k : ℤ} (hs : 2≤s) (hu : 4≤u) (hk : -u≤k) (hk' : k≤ -1) :
    0<phi2 s u k := by
  unfold phi2
  have h1 := mul_nonneg (show 0≤2*s-3 by omega) (show 0≤u-3 by omega)
  have h2 := mul_nonneg (show 0≤ -k-1 by omega) (show 0≤k+2*u by omega)
  have h3 : 0<(2*s-3)*(u-3) := mul_pos (by omega) (by omega)
  nlinarith

theorem phi2_pos_k {s u k : ℤ} (hs : 13≤s) (hu : 4≤u) (hus : u<s) (hk : 0≤k)
    (hbudget : (s+u)*(k+2)<s*u) : 0<phi2 s u k := by
  let S:ℚ:=s
  let U:ℚ:=u
  let K:ℚ:=k
  let H:=S*U/(S+U)
  let H0:=4*S/(S+4)
  have hsQ : 13≤S := by dsimp [S]; exact_mod_cast hs
  have huQ : 4≤U := by dsimp [U]; exact_mod_cast hu
  have husQ : U<S := by dsimp [U,S]; exact_mod_cast hus
  have hkQ : 0≤K := by dsimp [K]; exact_mod_cast hk
  have hbQ : (S+U)*(K+2)<S*U := by dsimp [S,U,K]; exact_mod_cast hbudget
  have hd : 0<S+U := by linarith
  have hd0 : 0<S+4 := by linarith
  have hH : H*(S+U)=S*U := by dsimp [H]; field_simp
  have hH0 : H0*(S+4)=4*S := by dsimp [H0]; field_simp
  have hkH : K+2<H := by
    apply (lt_div_iff₀ hd).2
    nlinarith only [hbQ]
  have hHhalf : 2*H≤S := by
    have h:=mul_nonneg (show 0≤S by linarith) (show 0≤S-U by linarith)
    have hh : (2*H)*(S+U)≤S*(S+U) := by nlinarith only [hH,h]
    by_contra! hbad
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hbad hd)
  have hH0half : 2*H0≤S := by
    have h:=mul_nonneg (show 0≤S by linarith) (show 0≤S-4 by linarith)
    have hh : (2*H0)*(S+4)≤S*(S+4) := by nlinarith only [hH0,h]
    by_contra! hbad
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hbad hd0)
  have hdiff : (H-H0)*((S+U)*(S+4))=S^2*(U-4) := by
    have a:=congrArg (fun z : ℚ=>z*(S+4)) hH
    have b:=congrArg (fun z : ℚ=>z*(S+U)) hH0
    nlinarith only [a,b]
  have hdprod : 0<(S+U)*(S+4) := mul_pos hd hd0
  have hden : (S+U)*(S+4)≤4*S^2 := by
    have h:=mul_le_mul (show S+U≤2*S by linarith) (show S+4≤2*S by linarith) (by linarith) (by linarith)
    nlinarith only [h]
  have hinc : U-4≤4*(H-H0) := by
    have hh:=mul_le_mul_of_nonneg_left hden (show 0≤U-4 by linarith)
    have hm : (U-4)*((S+U)*(S+4))≤(4*(H-H0))*((S+U)*(S+4)) := by nlinarith only [hh,hdiff]
    by_contra! hbad
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_right hbad hdprod)
  have hbase : 0<2*H0*S-H0^2+3*H0-6*S-4+7 := by
    have hp1 := mul_nonneg (show 0≤S-13 by linarith) (show 0≤S^2 by positivity)
    have hp2 := mul_nonneg (show 0≤S by linarith) (show 0≤S-13 by linarith)
    have hpoly : 0<2*S^3-17*S^2-24*S+48 := by nlinarith only [hp1,hp2,hsQ]
    have hmul : (2*H0*S-H0^2+3*H0-6*S-4+7)*(S+4)^2=2*S^3-17*S^2-24*S+48 := by
      dsimp [H0]
      field_simp
      ring
    have hsq : 0<(S+4)^2 := sq_pos_of_pos hd0
    exact pos_of_mul_pos_left (hmul ▸ hpoly) hsq.le
  have hmono : 2*H0*S-H0^2+3*H0-6*S-4+7≤2*H*S-H^2+3*H-6*S-U+7 := by
    have hdiff0 : 0≤H-H0 := by linarith
    have h1:=mul_nonneg hdiff0 (show 0≤S-H-H0+3 by linarith)
    have h2:=mul_nonneg (show 0≤H-H0 by linarith) (show 0≤S-4 by linarith)
    nlinarith only [h1,h2,hinc]
  have hprod := mul_pos (show 0<H-2-K by linarith) (show 0<H+K+2*U-1 by linarith)
  have hgood : 0<2*S*(U-3)-5*U+9-K*(1+2*U+K) := by
    nlinarith only [hbase,hmono,hprod,hH]
  unfold phi2
  dsimp [S,U,K] at hgood
  exact_mod_cast hgood
#print axioms phi2_nonpos_k
#print axioms phi2_pos_k


theorem strip_caseB_numeric {s u k Q : ℤ}
    (hs : 2≤s) (hu : 4≤u) (hus : u<s)
    (hposcase : 0≤k → 13≤s ∧ (s+u)*(k+2)<s*u)
    (hdemand : (s+u)^2+s^2+1≤Q+3*(2*s+u-2+k)+2*(2*s+u-2-k))
    (hsquare : 0≤u+k → Q≤2*(s-1)^2+(u+k)^2)
    (hlinear : u+k<0 → Q≤(s-1)*(2*s+u-2+k)) : False := by
  by_cases h : 0≤u+k
  · have hq:=hsquare h
    have hphi : 0<phi2 s u k := by
      by_cases hk : 0≤k
      · obtain ⟨hs13,hbudget⟩:=hposcase hk
        exact phi2_pos_k hs13 hu hus hk hbudget
      · exact phi2_nonpos_k hs hu (by omega) (by omega)
    unfold phi2 at hphi
    nlinarith only [hdemand,hq,hphi]
  · have hq:=hlinear (by omega)
    have hphi : 0<phi2 s u (-u) := phi2_nonpos_k hs hu (by omega) (by omega)
    have hmon := mul_nonneg (show 0≤s by omega) (show 0≤ -u-k by omega)
    unfold phi2 at hphi
    nlinarith only [hdemand,hq,hphi,hmon]
#print axioms strip_caseB_numeric


theorem strip_params {p r t : ℕ} (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r)) :
    (r+t+1)^2<2*p*r ∧ (1≤t → p+4≤r) := by
  have hspec:=HubEndpointCheck.strip_spec (p:=p) (j:=2*p+r) hp (by omega) (by omega)
  have he : 2*p+r-2*p=r := by omega
  simp only [he] at hspec
  have h0:=hspec.2.1 0 (by omega)
  simp only [Nat.zero_add,Nat.sub_zero] at h0
  have hcr : r+t+1<HubEndpointCheck.cr (2*p*r) := by omega
  refine ⟨?_,?_⟩
  · by_contra! h
    have hh:=(HubEndpointCheck.cr_le_iff (2*p*r) (r+t+1)).2 (by nlinarith only [h])
    omega
  · intro ht1
    have hb:=hspec.1
    have hβ:=HubEndpointCheck.beta_spec hp hr'
    have hb1 : 1<HubEndpointCheck.beta p r := by omega
    by_contra! hs
    have hB : HubEndpointCheck.B p r 1 := by
      unfold HubEndpointCheck.B
      norm_num
      have hrI : (r:ℤ)≤(p:ℤ)+3 := by exact_mod_cast (show r≤p+3 by omega)
      have hpI : (0:ℤ)≤p := by positivity
      have hm:=mul_nonneg hpI (show 0≤(p:ℤ)+3-r by linarith)
      nlinarith
    exact hβ.2.2.2 1 (by decide) hb1 hB
#print axioms strip_params


theorem strip_caseB_graph {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {p r t : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (hu : 4≤2*p-(r+t+1))
    (hX : X⊆W) (hsA : ∀ x y,A x y=A y x) (hlA : ∀ x,A x x=false)
    (hmix : ∀ v∈W,(∃ y∈X,ReachWithin A W v y) ∧ ∃ z∈W\X,ReachWithin A W v z)
    (hc : ∀ v∈W,stripVertexWeight A B W X R v≤p)
    (hdemand : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W X R v)
    (he : (insideEdges A W).card=2*p+r-1+t)
    (hmax : ∀ v∈W,degreeW A W v≤r+t+1) : False := by
  classical
  let s:=r+t+1
  let u:=2*p-s
  let e:=(insideEdges A W).card
  let N:=W.card
  let k:ℤ:=e-N
  let f:=fun v=>degreeW A W v-1
  let F:=∑ v∈W,f v
  let Q:=∑ v∈W,(f v)^2
  have hs : 2≤s := by dsimp [s]; omega
  have hsu : s+u=2*p := by dsimp [u,s]; omega
  have hus : u<s := by dsimp [u,s]; omega
  have hpos:=mixed_degree_positive hmix
  obtain ⟨hF,hD⟩:=degree_excess_sums hsA hlA hpos
  change F+N=2*e at hF
  change (∑ v∈W,degreeW A W v*(degreeW A W v+1))=Q+3*F+2*N at hD
  obtain ⟨hN,hDemand⟩:=strip_demand_degree hX hsA hlA (by omega) hc hdemand
  change 2*p+r≤N at hN
  rw [hD] at hDemand
  have hk : k≤(t:ℤ)-1 := by
    have hNi : 2*(p:ℤ)+r≤(N:ℤ) := by exact_mod_cast hN
    have heI' : (e:ℤ)=2*p+r-1+t := by
      dsimp [e]; rw [he]; push_cast [Nat.cast_sub (show 1≤2*p+r by omega)]
      rfl
    dsimp [k]; omega
  have hcap : ∀ v∈W,f v≤s-1 := by
    intro v hv; have h:=hmax v hv; dsimp [f,s]; omega
  obtain ⟨hpr,htbeta⟩:=strip_params hp hr hr' ht
  change s^2<2*p*r at hpr
  have hsI : (2:ℤ)≤s := by exact_mod_cast hs
  have huI : (4:ℤ)≤u := by exact_mod_cast hu
  have husI : (u:ℤ)<s := by exact_mod_cast hus
  have hsuI : (s:ℤ)+u=2*p := by exact_mod_cast hsu
  have hprI : (s:ℤ)^2+1≤2*p*r := by exact_mod_cast (show s^2+1≤2*p*r by omega)
  have hsEq : (s:ℤ)=r+t+1 := by dsimp [s]
  have heI : (e:ℤ)=2*s+u-2 := by
    dsimp [e]; rw [he]; push_cast [Nat.cast_sub (show 1≤2*p+r by omega)]
    linarith
  have hFI : (F:ℤ)=2*s+u-2+k := by
    have h:=congrArg (fun v:ℕ=>(v:ℤ)) hF
    push_cast at h
    dsimp [k]; linarith
  have hNI : (N:ℤ)=2*s+u-2-k := by dsimp [k]; linarith
  have hDI : (2*(p:ℤ)*(2*p+r))≤Q+3*F+2*N := by exact_mod_cast hDemand
  have hLower : ((s:ℤ)+u)^2+(s:ℤ)^2+1≤2*(p:ℤ)*(2*p+r) := by
    rw [hsuI]
    nlinarith only [hprI]
  have hDN : ((s:ℤ)+u)^2+(s:ℤ)^2+1≤Q+3*(2*s+u-2+k)+2*(2*s+u-2-k) := by
    rw [←hFI,←hNI]
    exact le_trans hLower hDI
  refine strip_caseB_numeric (k:=k) (Q:=(Q:ℤ)) hsI huI husI ?_ hDN ?_ ?_
  · intro hk0
    have ht1 : 1≤t := by omega
    have hr4:=htbeta ht1
    have hs13 : (13:ℤ)≤s := by exact_mod_cast (show 13≤s by dsimp [s]; omega)
    have hm : ((s:ℤ)+u)*(k+2)≤((s:ℤ)+u)*(t+1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hmul : ((s:ℤ)+u)*(s-(t+1))=2*p*r := by rw [hsuI]; nlinarith only [congrArg (fun x:ℤ=>2*(p:ℤ)*x) hsEq]
    exact ⟨hs13,by nlinarith only [hm,hprI,hmul]⟩
  · intro heta
    let a:ℕ:=((u:ℤ)+k).toNat
    have ha : (a:ℤ)=u+k := Int.toNat_of_nonneg heta
    have ha' : a≤s-1 := by
      have hh : (a:ℤ)≤(s:ℤ)-1 := by rw [ha]; omega
      exact_mod_cast (show (a:ℤ)≤((s-1:ℕ):ℤ) from by push_cast [show 1≤s by omega]; exact hh)
    have hF' : F=2*(s-1)+a := by
      zify [show 1≤s by omega]
      omega
    have hQ := sum_sq_budget W (s-1) f (by omega) hcap
    change Q≤squareBudget (s-1) F at hQ
    rw [hF',squareBudget_two (by omega) ha'] at hQ
    zify [show 1≤s by omega] at hQ
    rw [ha] at hQ
    exact hQ
  · intro heta
    have hQ : Q≤(s-1)*F := by
      change (∑ v∈W,(f v)^2)≤(s-1)*(∑ v∈W,f v)
      rw [mul_sum]
      exact sum_le_sum (fun v hv=>by nlinarith only [Nat.mul_le_mul_right (f v) (hcap v hv)])
    zify [show 1≤s by omega] at hQ
    rw [hFI] at hQ
    exact hQ
#print axioms strip_caseB_graph


theorem strip_caseB_u3_numeric {s t k Q : ℤ}
    (hs : 3≤s) (ht : 0≤t) (ht' : t≤1) (hs15 : t=1 → 15≤s) (hk : k≤t-1)
    (hdemand : (s+3)*(2*s+2-t)≤Q+3*(2*s+1+k)+2*(2*s+1-k))
    (hsquare : 0≤3+k → Q≤2*(s-1)^2+(3+k)^2)
    (hlinear : 3+k<0 → Q≤(s-1)*(2*s+1+k)) : False := by
  by_cases h : 0≤3+k
  · have hq:=hsquare h
    by_cases ht0 : t=0
    · have hm:=mul_nonneg (show 0≤ -k-1 by omega) (show 0≤k+6 by omega)
      subst t
      nlinarith only [hdemand,hq,hm,hs]
    · have ht1 : t=1 := by omega
      have hs' := hs15 ht1
      subst t
      have hm:=mul_nonneg (show 0≤ -k by omega) (show 0≤k+7 by omega)
      nlinarith only [hdemand,hq,hm,hs']
  · have hq:=hlinear (by omega)
    have hm := mul_nonneg (show 0≤s by omega) (show 0≤ -3-k by omega)
    by_cases ht0 : t=0
    · subst t
      nlinarith only [hdemand,hq,hm,hs]
    · have ht1 : t=1 := by omega
      have hs' := hs15 ht1
      subst t
      nlinarith only [hdemand,hq,hm,hs']
#print axioms strip_caseB_u3_numeric

theorem strip_caseB_u3_graph {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {p r t : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (hu : 2*p-(r+t+1)=3)
    (hX : X⊆W) (hsA : ∀ x y,A x y=A y x) (hlA : ∀ x,A x x=false)
    (hmix : ∀ v∈W,(∃ y∈X,ReachWithin A W v y) ∧ ∃ z∈W\X,ReachWithin A W v z)
    (hc : ∀ v∈W,stripVertexWeight A B W X R v≤p)
    (hdemand : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W X R v)
    (he : (insideEdges A W).card=2*p+r-1+t)
    (hmax : ∀ v∈W,degreeW A W v≤r+t+1) : False := by
  classical
  let s:=r+t+1
  let u:=2*p-s
  let e:=(insideEdges A W).card
  let N:=W.card
  let k:ℤ:=e-N
  let f:=fun v=>degreeW A W v-1
  let F:=∑ v∈W,f v
  let Q:=∑ v∈W,(f v)^2
  have hs : 3≤s := by dsimp [s]; omega
  have hsu : s+u=2*p := by dsimp [u,s]; omega
  have hpos:=mixed_degree_positive hmix
  obtain ⟨hF,hD⟩:=degree_excess_sums hsA hlA hpos
  change F+N=2*e at hF
  change (∑ v∈W,degreeW A W v*(degreeW A W v+1))=Q+3*F+2*N at hD
  obtain ⟨hN,hDemand⟩:=strip_demand_degree hX hsA hlA (by omega) hc hdemand
  change 2*p+r≤N at hN
  rw [hD] at hDemand
  have hk : k≤(t:ℤ)-1 := by
    have hNi : 2*(p:ℤ)+r≤(N:ℤ) := by exact_mod_cast hN
    have heI' : (e:ℤ)=2*p+r-1+t := by
      dsimp [e]; rw [he]; push_cast [Nat.cast_sub (show 1≤2*p+r by omega)]
      rfl
    dsimp [k]; omega
  have hcap : ∀ v∈W,f v≤s-1 := by
    intro v hv; have h:=hmax v hv; dsimp [f,s]; omega
  obtain ⟨hpr,htbeta⟩:=strip_params hp hr hr' ht
  change s^2<2*p*r at hpr
  have hsI : (3:ℤ)≤s := by exact_mod_cast hs
  have huI : (u:ℤ)=3 := by exact_mod_cast hu
  have hsuI : (s:ℤ)+u=2*p := by exact_mod_cast hsu
  have hprI : (s:ℤ)^2+1≤2*p*r := by exact_mod_cast (show s^2+1≤2*p*r by omega)
  have hsEq : (s:ℤ)=r+t+1 := by dsimp [s]
  have heI : (e:ℤ)=2*s+u-2 := by
    dsimp [e]; rw [he]; push_cast [Nat.cast_sub (show 1≤2*p+r by omega)]
    linarith
  have hFI : (F:ℤ)=2*s+u-2+k := by
    have h:=congrArg (fun v:ℕ=>(v:ℤ)) hF
    push_cast at h
    dsimp [k]; linarith
  have hNI : (N:ℤ)=2*s+u-2-k := by dsimp [k]; linarith
  have hDI : (2*(p:ℤ)*(2*p+r))≤Q+3*F+2*N := by exact_mod_cast hDemand

  have ht' : t≤1 := by
    by_contra! h
    have htI : (2:ℤ)≤t := by exact_mod_cast (show 2≤t by omega)
    have hmul : (2*(p:ℤ))*r=((s:ℤ)+3)*(s-t-1) := by
      rw [←hsuI,huI]
      nlinarith only [congrArg (fun x:ℤ=>((s:ℤ)+3)*x) hsEq]
    have hh:=mul_nonneg (show 0≤(s:ℤ)+3 by omega) (show 0≤(t:ℤ)-2 by omega)
    nlinarith only [hprI,hmul,hh,hsI]
  have hs15 : (t:ℤ)=1 → 15≤(s:ℤ) := by
    intro ht1
    have htN : t=1 := by exact_mod_cast ht1
    have hr4:=htbeta (by omega)
    exact_mod_cast (show 15≤s by dsimp [s,u] at *; omega)
  have hLower : ((s:ℤ)+3)*(2*s+2-t)=2*(p:ℤ)*(2*p+r) := by
    rw [←hsuI,huI]
    nlinarith only [congrArg (fun x:ℤ=>((s:ℤ)+3)*x) hsEq]
  have hDN : ((s:ℤ)+3)*(2*s+2-t)≤Q+3*(2*s+1+k)+2*(2*s+1-k) := by
    rw [hLower]
    have hFI' : (F:ℤ)=2*s+1+k := by rw [hFI,huI]; ring
    have hNI' : (N:ℤ)=2*s+1-k := by rw [hNI,huI]; ring
    rw [←hFI',←hNI']
    exact hDI
  refine strip_caseB_u3_numeric (k:=k) (Q:=(Q:ℤ)) hsI (by positivity) (by exact_mod_cast ht') hs15 hk hDN ?_ ?_
  · intro heta
    let a:ℕ:=(3+k).toNat
    have ha : (a:ℤ)=3+k := Int.toNat_of_nonneg heta
    have ha' : a≤s-1 := by
      have hh : (a:ℤ)≤(s:ℤ)-1 := by rw [ha]; omega
      exact_mod_cast (show (a:ℤ)≤((s-1:ℕ):ℤ) from by push_cast [show 1≤s by omega]; exact hh)
    have hF' : F=2*(s-1)+a := by
      zify [show 1≤s by omega]
      omega
    have hQ := sum_sq_budget W (s-1) f (by omega) hcap
    change Q≤squareBudget (s-1) F at hQ
    rw [hF',squareBudget_two (by omega) ha'] at hQ
    zify [show 1≤s by omega] at hQ
    rw [ha] at hQ
    exact hQ
  · intro heta
    have hQ : Q≤(s-1)*F := by
      change (∑ v∈W,(f v)^2)≤(s-1)*(∑ v∈W,f v)
      rw [mul_sum]
      exact sum_le_sum (fun v hv=>by nlinarith only [Nat.mul_le_mul_right (f v) (hcap v hv)])
    zify [show 1≤s by omega] at hQ
    rw [hFI,huI] at hQ
    nlinarith only [hQ]
#print axioms strip_caseB_u3_graph


theorem strip_comp_small_gap {p s e f : ℤ} (hp : 3≤p) (hs : 2≤s) (hs' : s≤2*p-2)
    (he : s-1≤e) (hf : 2*f≤s^2) : f<p*e := by
  have h:=mul_nonneg (show 0≤s-2 by omega) (show 0≤2*p-2-s by omega)
  have he' := mul_le_mul_of_nonneg_left he (show 0≤p by omega)
  nlinarith only [h,he',hf,hp]

theorem strip_comp_surplus {p s e f : ℤ} (hp : 3≤p) (hs : 2≤s)
    (he : s-1≤e) (hf : 2*f≤s^2) (hcap : f≤p*s) :
    f-p*e≤p ∧ (0<f-p*e → 2*p≤s ∧ e=s-1) := by
  have he' := mul_le_mul_of_nonneg_left he (show 0≤p by omega)
  refine ⟨by nlinarith only [he',hcap],?_⟩
  intro hpos
  have heq : e=s-1 := by
    by_contra! hn
    have he2 : s≤e := by omega
    have h2:=mul_le_mul_of_nonneg_left he2 (show 0≤p by omega)
    omega
  refine ⟨?_,heq⟩
  by_contra! hsmall
  by_cases h : s≤2*p-2
  · have hc:=strip_comp_small_gap hp hs h he hf
    omega
  · have hsize : s=2*p-1 := by omega
    subst s
    have hf' : 2*f≤(2*p-1)^2 := hf
    have hpoly : (2*p-1)^2=2*(p*(2*p-2))+1 := by ring
    rw [hpoly] at hf'
    have hle : f≤p*(2*p-2) := by omega
    have he'' : e=2*p-2 := by omega
    rw [he''] at hpos
    omega
#print axioms strip_comp_small_gap
#print axioms strip_comp_surplus


theorem strip_u2_single_component {ι : Type*} (Q : Finset ι) (p : ℤ) (s e f : ι→ℤ)
    (hp : 3≤p)
    (hlocal : ∀ i∈Q,2≤s i ∧ s i-1≤e i ∧ 2*f i≤(s i)^2 ∧ f i≤p*s i)
    (he : ∑ i∈Q,e i=4*p-4)
    (hd : p*(4*p-3)≤∑ i∈Q,f i) :
    ∃ c∈Q,Q={c} ∧ e c=s c-1 ∧ f c=p*s c := by
  classical
  let g:=fun i=>f i-p*e i
  have hsum : p≤∑ i∈Q,g i := by
    dsimp [g]; rw [sum_sub_distrib,←mul_sum,he]
    nlinarith only [hd]
  have hbound : ∀ i∈Q,g i≤p ∧ (0<g i → 2*p≤s i ∧ e i=s i-1) := by
    intro i hi
    obtain ⟨hs,he,hf,hc⟩:=hlocal i hi
    exact strip_comp_surplus hp hs he hf hc
  have hpos : ∃ c∈Q,0<g c := by
    by_contra! h
    have hsum' : ∑ i∈Q,g i≤∑ _i∈Q,0 := sum_le_sum h
    simp at hsum'
    omega
  obtain ⟨c,hc,hgc⟩:=hpos
  have hC := (hbound c hc).2 hgc
  have hnonneg : ∀ i∈Q,0≤e i := by intro i hi; have h:=hlocal i hi; omega
  have huniq : ∀ i∈Q.erase c,g i≤0 := by
    intro i hi
    by_contra! hgi
    have hiQ:=(mem_erase.mp hi).2
    have hiC:=(mem_erase.mp hi).1
    have hI:=(hbound i hiQ).2 hgi
    have hsub : ({i,c}:Finset ι)⊆Q := by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption
    have hE : ∑ x∈({i,c}:Finset ι),e x≤∑ x∈Q,e x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _=>hnonneg x hx)
    rw [sum_insert (by simp [hiC]),sum_singleton,he] at hE
    omega
  have hpart : (∑ i∈Q.erase c,g i)+g c=∑ i∈Q,g i := sum_erase_add Q g hc
  have hle : ∑ i∈Q.erase c,g i≤0 := by
    calc
      _≤∑ _i∈Q.erase c,0 := sum_le_sum huniq
      _=0 := by simp
  have hgc' : g c=p := by have h:=(hbound c hc).1; omega
  have hZ : ∀ i∈Q.erase c,g i=0 := by
    intro i hi
    have hrest : ∑ x∈(Q.erase c).erase i,g x≤0 := by
      calc
        _≤∑ _x∈(Q.erase c).erase i,0 := sum_le_sum (fun x hx=>huniq x (mem_erase.mp hx).2)
        _=0 := by simp
    have hsplit : (∑ x∈(Q.erase c).erase i,g x)+g i=∑ x∈Q.erase c,g x := sum_erase_add (Q.erase c) g hi
    have h := huniq i hi
    omega
  have hQ : Q.erase c=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ⟨hs,hei,hfi,_⟩:=hlocal i (mem_erase.mp hi).2
    have hsize : 2*p-1≤s i := by
      by_contra! hn
      have hg:=strip_comp_small_gap hp hs (by omega) hei hfi
      have hz:=hZ i hi
      change f i-p*e i=0 at hz
      omega
    have hsub : ({i,c}:Finset ι)⊆Q := by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl
      · exact (mem_erase.mp hi).2
      · exact hc
    have hE : ∑ x∈({i,c}:Finset ι),e x≤∑ x∈Q,e x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _=>hnonneg x hx)
    rw [sum_insert (by simp [(mem_erase.mp hi).1]),sum_singleton,he] at hE
    omega
  refine ⟨c,hc,?_,hC.2,?_⟩
  · rw [←insert_erase hc,hQ]; simp
  · change f c-p*e c=p at hgc'
    rw [hC.2] at hgc'
    nlinarith only [hgc']
#print axioms strip_u2_single_component


theorem leaf_neighbour_unique {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {x : Fin n}
    (h : degreeW A W x=1) :
    ∃ y∈W,A x y=true ∧ ∀ z∈W,A x z=true → z=y := by
  classical
  obtain ⟨y,hy⟩:=card_eq_one.mp h
  have hmem : y∈nbr A x∩W := by rw [hy]; simp
  refine ⟨y,(mem_inter.mp hmem).2,(mem_filter.mp (mem_inter.mp hmem).1).2,?_⟩
  intro z hz hAz
  have hz' : z∈nbr A x∩W:=mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hAz⟩,hz⟩
  rw [hy] at hz'
  exact mem_singleton.mp hz'

theorem leaf_near_closedNbr {A : Fin n→Fin n→Bool} {W C : Finset (Fin n)} {x y : Fin n}
    (hs : ∀ x y,A x y=A y x) (hC : C⊆W) (hxy : A x y=true)
    (huniq : ∀ z∈W,A x z=true → z=y) :
    nearOpposite A W C x⊆closedNbrW A W y := by
  classical
  intro z hz
  have hzW:=hC (mem_filter.mp hz).1
  have hN:=(mem_filter.mp hz).2
  apply mem_filter.mpr
  refine ⟨hzW,?_⟩
  rcases hN with h|h|⟨v,hv,hxv,hvz⟩
  · subst z; exact Or.inr (by rw [hs y x]; exact hxy)
  · exact Or.inl (huniq z hzW h)
  · have he := huniq v hv hxv
    subst v; exact Or.inr hvz

theorem oppositeSet_subset {W X : Finset (Fin n)} (hX : X⊆W) (v : Fin n) :
    oppositeSet W X v⊆W := by
  classical
  unfold oppositeSet
  split
  · exact sdiff_subset
  · exact hX

theorem strip_leaf_neighbor_not_leaf {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {x y : Fin n} {p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hX : X⊆W) (hy : y∈W) (hp : 3≤p)
    (hxy : A x y=true) (huniq : ∀ z∈W,A x z=true → z=y)
    (hxnear : p≤(nearOpposite A W (oppositeSet W X x) x).card) :
    2≤degreeW A W y := by
  have hh := card_le_card (leaf_near_closedNbr hs (oppositeSet_subset hX x) hxy huniq)
  rw [closedNbrW_card hy hl] at hh
  omega
#print axioms leaf_neighbour_unique
#print axioms leaf_near_closedNbr
#print axioms strip_leaf_neighbor_not_leaf


theorem degreeW_split {A : Fin n→Fin n→Bool} {W C L : Finset (Fin n)} (hW : W=C∪L) (hCL : Disjoint C L) (v : Fin n) :
    degreeW A W v=degreeW A C v+degreeW A L v := by
  classical
  unfold degreeW
  rw [hW,inter_union_distrib_left,card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hy
  exact Finset.disjoint_left.mp hCL (mem_inter.mp hx).2 (mem_inter.mp hy).2

theorem strip_core_leaf_support {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hX : X⊆W) (hp : 3≤p)
    (hpos : ∀ v∈W,1≤degreeW A W v)
    (hnear : ∀ v∈W,p≤(nearOpposite A W (oppositeSet W X v) v).card)
    (he : (insideEdges A W).card+1=W.card) :
    let L:=W.filter fun x=>degreeW A W x=1
    let C:=W\L
    ∃ y∈C,degreeW A C y≤1 ∧ ∃ x∈L,A x y=true := by
  classical
  dsimp only
  let L:=W.filter fun x=>degreeW A W x=1
  let C:=W\L
  have hL : L⊆W := filter_subset _ _
  have hC : C⊆W := sdiff_subset
  have hCL : Disjoint C L := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 hy
  have hW : W=C∪L := by rw [sdiff_union_of_subset hL]
  have hcard : W.card=C.card+L.card := by rw [←card_union_of_disjoint hCL,←hW]
  have hLC : ∀ x∈L,degreeW A C x=1 := by
    intro x hx
    have hxW:=hL hx
    have hdeg:=(mem_filter.mp hx).2
    obtain ⟨y,hy,hxy,huniq⟩:=leaf_neighbour_unique hdeg
    have hyC : y∈C := by
      have hyD:=strip_leaf_neighbor_not_leaf hs hl hX hy hp hxy huniq (hnear x hxW)
      refine mem_sdiff.mpr ⟨hy,?_⟩
      intro h
      have hh:=(mem_filter.mp h).2
      omega
    have hEq : nbr A x∩C={y} := by
      ext z
      simp only [mem_inter,mem_singleton]
      constructor
      · intro ⟨hz,hzC⟩
        exact huniq z (hC hzC) (mem_filter.mp hz).2
      · intro h
        subst z
        exact ⟨mem_filter.mpr ⟨mem_univ _,hxy⟩,hyC⟩
    unfold degreeW
    rw [hEq,card_singleton]
  have hLCsum : ∑ x∈L,degreeW A C x=L.card := by
    calc
      _=∑ _x∈L,1 := sum_congr rfl hLC
      _=_ := by simp
  have hcross : ∑ y∈C,degreeW A L y=L.card := by
    unfold degreeW
    rw [crossF_count C L hs]
    exact hLCsum
  have hLsum : ∑ x∈L,degreeW A W x=L.card := by
    calc
      _=∑ _x∈L,1 := sum_congr rfl (fun x hx=>(mem_filter.mp hx).2)
      _=_ := by simp
  have hCsum : ∑ x∈C,degreeW A W x=(∑ x∈C,degreeW A C x)+L.card := by
    calc
      _=∑ x∈C,(degreeW A C x+degreeW A L x) := sum_congr rfl (fun x _=>degreeW_split hW hCL x)
      _=_ := by rw [sum_add_distrib,hcross]
  have hSum : (∑ x∈C,degreeW A C x)+2*L.card=2*(insideEdges A W).card := by
    have h:=sum_degreeW (A:=A) (W:=W) hs hl
    have hp : (∑ x∈C,degreeW A W x)+(∑ x∈L,degreeW A W x)=∑ x∈W,degreeW A W x := by
      rw [←sum_union hCL,←hW]
    rw [hCsum,hLsum,h] at hp
    omega
  have hy : ∃ y∈C,degreeW A C y≤1 := by
    by_contra! hy
    have hsum : 2*C.card≤∑ y∈C,degreeW A C y := by
      calc
        _=∑ _y∈C,2 := by simp [Nat.mul_comm]
        _≤_ := sum_le_sum (fun y hyC=>by have h:=hy y hyC; omega)
    omega
  obtain ⟨y,hyC,hydeg⟩:=hy
  have hyW := hC hyC
  have hy2 : 2≤degreeW A W y := by
    have hh:=hpos y hyW
    by_contra! h
    have h' : degreeW A W y=1 := by omega
    exact (mem_sdiff.mp hyC).2 (mem_filter.mpr ⟨hyW,h'⟩)
  have hspl:=degreeW_split (A:=A) hW hCL y
  have hLpos : 0<degreeW A L y := by omega
  obtain ⟨x,hx⟩:=card_pos.mp hLpos
  exact ⟨y,hyC,hydeg,x,(mem_inter.mp hx).2,by rw [hs]; exact (mem_filter.mp (mem_inter.mp hx).1).2⟩
#print axioms degreeW_split
#print axioms strip_core_leaf_support


theorem strip_tree_large_vertex {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hX : X⊆W) (hp : 3≤p)
    (hpos : ∀ v∈W,1≤degreeW A W v)
    (hnear : ∀ v∈W,p≤(nearOpposite A W (oppositeSet W X v) v).card)
    (he : (insideEdges A W).card+1=W.card) :
    ∃ y∈W,2*p≤degreeW A W y+1 := by
  classical
  let L:=W.filter fun x=>degreeW A W x=1
  let C:=W\L
  obtain ⟨y,hyC,hydeg,x,hxL,hxy⟩:=strip_core_leaf_support hs hl hX hp hpos hnear he
  change y∈C at hyC
  change degreeW A C y≤1 at hydeg
  change x∈L at hxL
  have hyW:= (mem_sdiff.mp hyC).1
  have hxW:=(mem_filter.mp hxL).1
  have hxD:=(mem_filter.mp hxL).2
  obtain ⟨y',hy',hxy',huniq⟩:=leaf_neighbour_unique hxD
  have heq:=huniq y hyW hxy
  subst y'
  let S:=nearOpposite A W (oppositeSet W X x) x
  have hS : S⊆closedNbrW A W y:=leaf_near_closedNbr hs (oppositeSet_subset hX x) hxy huniq
  have hSC : p≤S.card := hnear x hxW
  have hC : C⊆W := sdiff_subset
  have hCC : C∩closedNbrW A W y=closedNbrW A C y := by
    ext v
    simp only [closedNbrW,mem_inter,mem_filter]
    constructor
    · intro ⟨hv,_,hh⟩; exact ⟨hv,hh⟩
    · intro ⟨hv,hh⟩; exact ⟨hv,hC hv,hh⟩
  have hCcap : (C∩closedNbrW A W y).card≤2 := by rw [hCC,closedNbrW_card hyC hl]; omega
  have hZ : ∃ z∈S,z∈L := by
    by_contra! h
    have hsub : S⊆C∩closedNbrW A W y := by
      intro v hv
      have hvC : v∈C := mem_sdiff.mpr ⟨(mem_filter.mp (hS hv)).1,h v hv⟩
      exact mem_inter.mpr ⟨hvC,hS hv⟩
    have hh:=card_le_card hsub
    omega
  obtain ⟨z,hzS,hzL⟩:=hZ
  have hzW:=(mem_filter.mp hzL).1
  have hzD:=(mem_filter.mp hzL).2
  have hzne : z≠y := fun h=>(mem_sdiff.mp hyC).2 (h ▸ hzL)
  have hyz : A y z=true := by
    rcases (mem_filter.mp (hS hzS)).2 with hh|hh
    · exact (hzne hh).elim
    · exact hh
  have hzy : A z y=true := by rw [hs z y]; exact hyz
  obtain ⟨y'',hy'',hzy',huniq'⟩:=leaf_neighbour_unique hzD
  have heq':=huniq' y hyW hzy
  subst y''
  let T:=nearOpposite A W (oppositeSet W X z) z
  have hT : T⊆closedNbrW A W y:=leaf_near_closedNbr hs (oppositeSet_subset hX z) hzy huniq'
  have hTC : p≤T.card := hnear z hzW
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have hxv := (mem_filter.mp hv).1
    have hzv := (mem_filter.mp hv').1
    have hxz := (mem_filter.mp hzS).1
    by_cases hxX : x∈X
    · rw [oppositeSet,ite_eq_left hxX] at hxv hxz
      have hzX := (mem_sdiff.mp hxz).2
      rw [oppositeSet,ite_eq_right hzX] at hzv
      exact (mem_sdiff.mp hxv).2 hzv
    · rw [oppositeSet,ite_eq_right hxX] at hxv hxz
      rw [oppositeSet,ite_eq_left hxz] at hzv
      exact (mem_sdiff.mp hzv).2 hxv
  have hUnion : S∪T⊆closedNbrW A W y:=union_subset hS hT
  have hh:=card_le_card hUnion
  rw [card_union_of_disjoint hdis,closedNbrW_card hyW hl] at hh
  exact ⟨y,hyW,by omega⟩
#print axioms strip_tree_large_vertex


theorem active_component_edges_sum {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) :
    (∑ q∈activeRoots A b X R,(insideEdges A (comp A b q)).card)=
      (insideEdges A (activeVertices A b X R)).card := by
  classical
  let U:=activeRoots A b X R
  let E:=fun q=>insideEdges A (comp A b q)
  let W:=activeVertices A b X R
  have hdis : (↑U : Set (Fin n)).PairwiseDisjoint E := by
    intro x hx y hy hne
    change Disjoint (E x) (E y)
    rw [Finset.disjoint_left]
    intro e he he'
    have hxz:=(comp_mem.mp (mem_filter.mp he).2.1).2
    have hyz:=(comp_mem.mp (mem_filter.mp he').2.1).2
    exact hne (root_sep hs (mem_filter.mp hx).1 (mem_filter.mp hy).1 (hxz.trans (reach_symm hs hyz)))
  have hEq : U.biUnion E=insideEdges A W := by
    ext e
    constructor
    · intro he
      obtain ⟨q,hq,heq⟩:=mem_biUnion.mp he
      have hh:=mem_filter.mp heq
      exact mem_filter.mpr ⟨hh.1,mem_biUnion.mpr ⟨q,hq,hh.2.1⟩,mem_biUnion.mpr ⟨q,hq,hh.2.2⟩⟩
    · intro he
      obtain ⟨hE,hxW,hyW⟩:=mem_filter.mp he
      obtain ⟨q,hq,hxq⟩:=mem_biUnion.mp hxW
      have hyb : e.2≠b := by intro h; exact activeVertices_no_hub (h ▸ hyW)
      have hxy := (mem_filter.mp hE).2.2
      have hx := comp_mem.mp hxq
      have hyq := comp_mem.mpr ⟨hyb,component_neighbor hx.2 hx.1 hyb hxy⟩
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hE,hxq,hyq⟩⟩
  rw [←hEq,card_biUnion hdis]

theorem active_component_vertex_partition {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) :
    (↑(activeRoots A b X R) : Set (Fin n)).PairwiseDisjoint (comp A b) := by
  classical
  intro x hx y hy hne
  change Disjoint (comp A b x) (comp A b y)
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact hne (root_sep hs (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((comp_mem.mp hz).2.trans (reach_symm hs (comp_mem.mp hz').2)))
#print axioms active_component_edges_sum
#print axioms active_component_vertex_partition


theorem active_component_subset {A : Fin n→Fin n→Bool} {b q : Fin n} {X R : Finset (Fin n)}
    (hq : q∈activeRoots A b X R) :
    comp A b q⊆activeVertices A b X R := by
  classical
  intro x hx
  exact mem_biUnion.mpr ⟨q,hq,hx⟩

theorem near_in_active_component {A : Fin n→Fin n→Bool} {b q v w : Fin n} {X R : Finset (Fin n)}
    (hv : v∈comp A b q) (hw : w∈activeVertices A b X R)
    (hn : stripNear A (activeVertices A b X R) v w) : w∈comp A b q := by
  have hvb:=(comp_mem.mp hv).1
  have hwb : w≠b := fun h=>activeVertices_no_hub (h ▸ hw)
  have hvr := (comp_mem.mp hv).2
  refine comp_mem.mpr ⟨hwb,?_⟩
  rcases hn with h|h|⟨z,hz,hvz,hzw⟩
  · subst w; exact hvr
  · exact component_neighbor hvr hvb hwb h
  · have hzb : z≠b := fun h=>activeVertices_no_hub (h ▸ hz)
    exact component_neighbor (component_neighbor hvr hvb hzb hvz) hzb hwb hzw

theorem active_component_opposite_cap {A B : Fin n→Fin n→Bool} {b q v : Fin n} {X R Z O : Finset (Fin n)}
    (hZ : Z⊆activeVertices A b X R) (hv : v∈comp A b q) :
    let W:=activeVertices A b X R
    let C:=comp A b q
    stripVertexWeight A B W Z O v≤((if v∈Z then (C\Z).card else (C∩Z).card):ℤ) := by
  classical
  dsimp only
  let W:=activeVertices A b X R
  let C:=comp A b q
  have hsub : nearOpposite A W (oppositeSet W Z v) v⊆(if v∈Z then C\Z else C∩Z) := by
    intro w hw
    obtain ⟨hwO,hwN⟩:=mem_filter.mp hw
    have hwW:=oppositeSet_subset hZ v hwO
    have hwC:=near_in_active_component hv hwW hwN
    by_cases hvZ : v∈Z
    · rw [oppositeSet,ite_eq_left hvZ] at hwO
      rw [ite_eq_left hvZ]
      exact mem_sdiff.mpr ⟨hwC,(mem_sdiff.mp hwO).2⟩
    · rw [oppositeSet,ite_eq_right hvZ] at hwO
      rw [ite_eq_right hvZ]
      exact mem_inter.mpr ⟨hwC,hwO⟩
  unfold stripVertexWeight
  change ((nearOpposite A W (oppositeSet W Z v) v).card:ℤ)-(stripAllowedSet A B W Z O v).card≤_
  have hc:=card_le_card hsub
  apply le_trans (sub_le_self _ (Int.natCast_nonneg _))
  by_cases hvZ : v∈Z
  · simp only [ite_eq_left hvZ] at hc ⊢; exact_mod_cast hc
  · simp only [ite_eq_right hvZ] at hc ⊢; exact_mod_cast hc

theorem active_component_supply {A B : Fin n→Fin n→Bool} {b q : Fin n} {X R Z O : Finset (Fin n)} {p : ℕ}
    (_hp : 3≤p) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hXR : Disjoint X R)
    (hZ : Z⊆activeVertices A b X R) (hq : q∈activeRoots A b X R)
    (hcap : ∀ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R) Z O v≤p) :
    let C:=comp A b q
    let s:ℤ:=C.card
    let e:ℤ:=(insideEdges A C).card
    let f:ℤ:=∑ v∈C,stripVertexWeight A B (activeVertices A b X R) Z O v
    2≤s ∧ s-1≤e ∧ 2*f≤s^2 ∧ f≤p*s := by
  classical
  dsimp only
  let W:=activeVertices A b X R
  let C:=comp A b q
  let t:=stripVertexWeight A B W Z O
  let Zc:=C∩Z
  let Yc:=C\Z
  have hsub : C⊆W := active_component_subset hq
  have hmix:=(mem_filter.mp hq).2
  obtain ⟨x,hx⟩:=card_pos.mp hmix.1
  obtain ⟨y,hy⟩:=card_pos.mp hmix.2
  have hne : x≠y := fun h=>Finset.disjoint_left.mp hXR (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hy).1)
  have hTwo : ({x,y}:Finset (Fin n))⊆C := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · subst z; exact (mem_inter.mp hx).2
    · have hh:=mem_singleton.mp h; subst z; exact (mem_inter.mp hy).2
  have h2:=card_le_card hTwo
  rw [card_insert_of_notMem (by simp [hne]),card_singleton] at h2
  have hE : C.card-1≤(insideEdges A C).card := by
    rw [←reindex_edges (G:=A)]
    exact connected_edges_lower (by omega) (reindex_connected hs hl)
  have hdis : Disjoint Zc Yc := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp hv').2 (mem_inter.mp hv).2
  have hpart : Zc∪Yc=C := by
    ext x
    simp only [Zc,Yc,mem_union,mem_inter,mem_sdiff]
    tauto
  have hsum : Zc.card+Yc.card=C.card := by rw [←card_union_of_disjoint hdis,hpart]
  have hcapZ : ∀ v∈Zc,t v≤(Yc.card:ℤ) := by
    intro v hv
    have hh:=active_component_opposite_cap (A:=A) (B:=B) (O:=O) hZ (mem_inter.mp hv).1
    simpa [ite_eq_left (mem_inter.mp hv).2] using hh
  have hcapY : ∀ v∈Yc,t v≤(Zc.card:ℤ) := by
    intro v hv
    have hh:=active_component_opposite_cap (A:=A) (B:=B) (O:=O) hZ (mem_sdiff.mp hv).1
    simpa [ite_eq_right (mem_sdiff.mp hv).2] using hh
  have hf : ∑ v∈C,t v≤2*(Zc.card:ℤ)*(Yc.card:ℤ) := by
    have hZsum:=sum_le_sum hcapZ
    have hYsum:=sum_le_sum hcapY
    simp only [sum_const,nsmul_eq_mul] at hZsum hYsum
    have hsplit : (∑ v∈Zc,t v)+(∑ v∈Yc,t v)=∑ v∈C,t v := by rw [←sum_union hdis,hpart]
    nlinarith only [hZsum,hYsum,hsplit]
  have hsumI : (Zc.card:ℤ)+(Yc.card:ℤ)=C.card := by exact_mod_cast hsum
  have hs2 : 2*(∑ v∈C,t v)≤(C.card:ℤ)^2 := by nlinarith only [hf,hsumI,congrArg (fun x:ℤ=>x*x) hsumI,sq_nonneg ((Zc.card:ℤ)-Yc.card)]
  have hpC : ∑ v∈C,t v≤(p:ℤ)*C.card := by
    have h:=sum_le_sum (fun v hv=>hcap v (hsub hv))
    simpa [Int.mul_comm] using h
  exact ⟨by exact_mod_cast h2,by
    have hh : 1≤C.card := by omega
    have hEi : ((C.card-1:ℕ):ℤ)≤((insideEdges A C).card:ℤ) := by exact_mod_cast hE
    rw [Nat.cast_sub hh] at hEi
    exact hEi,hs2,hpC⟩
#print axioms active_component_supply


theorem strip_u2_active_tree {A B : Fin n→Fin n→Bool} {b : Fin n} {X R Z O : Finset (Fin n)} {p : ℕ}
    (hp : 3≤p) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hXR : Disjoint X R)
    (hZ : Z⊆activeVertices A b X R)
    (hcap : ∀ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R) Z O v≤p)
    (he : (insideEdges A (activeVertices A b X R)).card=4*p-4)
    (hd : ((p*(4*p-3):ℕ):ℤ)≤∑ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R) Z O v) :
    let W:=activeVertices A b X R
    (insideEdges A W).card+1=W.card ∧
      ∀ v∈W,stripVertexWeight A B W Z O v=p := by
  classical
  dsimp only
  let W:=activeVertices A b X R
  let U:=activeRoots A b X R
  let t:=stripVertexWeight A B W Z O
  let s:=fun q=>(comp A b q).card
  let e:=fun q=>(insideEdges A (comp A b q)).card
  let f:=fun q=>∑ v∈comp A b q,t v
  have hE := active_component_edges_sum (b:=b) (X:=X) (R:=R) hs
  change (∑ q∈U,e q)=(insideEdges A W).card at hE
  rw [he] at hE
  have hE' : ∑ q∈U,(e q:ℤ)=4*(p:ℤ)-4 := by
    rw [←Nat.cast_sum,hE]
    push_cast [show 4≤4*p by omega]
    rfl
  have hSum : ∑ q∈U,f q=∑ v∈W,t v := by
    change (∑ q∈U,∑ v∈comp A b q,t v)=∑ v∈U.biUnion (comp A b),t v
    exact (sum_biUnion (active_component_vertex_partition hs)).symm
  have hd' : (p:ℤ)*(4*p-3)≤∑ q∈U,f q := by
    rw [hSum]
    push_cast [show 3≤4*p by omega] at hd
    exact hd
  have hlocal : ∀ q∈U,2≤(s q:ℤ) ∧ (s q:ℤ)-1≤(e q:ℤ) ∧ 2*f q≤(s q:ℤ)^2 ∧ f q≤(p:ℤ)*s q := by
    intro q hq
    exact active_component_supply hp hs hl hXR hZ hq hcap
  obtain ⟨c,hc,hU,hec,hfc⟩:=strip_u2_single_component U (p:ℤ) (fun q=>(s q:ℤ)) (fun q=>(e q:ℤ)) f (by exact_mod_cast hp) hlocal hE' hd'
  have hW : W=comp A b c := by change U.biUnion (comp A b)=_; rw [hU]; simp
  have heW : (insideEdges A W).card+1=W.card := by
    rw [hW]
    change (e c).succ=s c
    omega
  have hfc' : (∑ v∈W,t v)=(p:ℤ)*W.card := by
    rw [hW]
    exact hfc
  refine ⟨heW,?_⟩
  intro v hv
  have hh : t v≤(p:ℤ) := hcap v hv
  by_contra! hn
  change t v≠(p:ℤ) at hn
  have hsplit : (∑ x∈W.erase v,t x)+t v=∑ x∈W,t x := sum_erase_add W t hv
  have hsub : (∑ x∈W.erase v,t x)≤(p:ℤ)*(W.card-1) := by
    have h:=sum_le_sum (s:=W.erase v) (fun x hx=>hcap x (mem_erase.mp hx).2)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hv] at h
    have hcard : 1≤W.card := card_pos.mpr ⟨v,hv⟩
    change (∑ x∈W.erase v,t x)≤((W.card-1:ℕ):ℤ)*(p:ℤ) at h
    rw [Nat.cast_sub hcard] at h
    norm_num at h
    nlinarith only [h]
  rw [hfc'] at hsplit
  have hlt : t v<(p:ℤ) := lt_of_le_of_ne hh hn
  nlinarith only [hsub,hsplit,hlt]
#print axioms strip_u2_active_tree


theorem strip_u2_active_graph {A B : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} {p r t : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (hu : 2*p-(r+t+1)=2)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hXR : Disjoint X R)
    (he : (insideEdges A (activeVertices A b X R)).card=2*p+r-1+t)
    (hc : ∀ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R)
      (X∩activeVertices A b X R) (R∩activeVertices A b X R) v≤p)
    (hd : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈activeVertices A b X R,
      stripVertexWeight A B (activeVertices A b X R) (X∩activeVertices A b X R) (R∩activeVertices A b X R) v)
    (hmax : ∀ v∈activeVertices A b X R,degreeW A (activeVertices A b X R) v≤2*p-2) : False := by
  classical
  let W:=activeVertices A b X R
  let Z:=X∩W
  let O:=R∩W
  obtain ⟨hpr,_⟩:=strip_params hp hr hr' ht
  have hrEq : r=2*p-3 := by
    by_contra! hh
    have hrl : r≤2*p-4 := by omega
    have hmul := Nat.mul_le_mul_left (2*p) hrl
    have hs : r+t+1=2*p-2 := by omega
    rw [hs] at hpr
    zify [show 2≤2*p by omega, show 4≤2*p by omega] at hmul hpr
    nlinarith only [hmul,hpr]
  have ht0 : t=0 := by omega
  subst r; subst t
  have he' : (insideEdges A W).card=4*p-4 := by
    change (insideEdges A W).card=2*p+(2*p-3)-1+0 at he
    omega
  have hj : 2*p+(2*p-3)=4*p-3 := by omega
  rw [hj] at hd
  have hZ : Z⊆W := inter_subset_right
  obtain ⟨hE,hT⟩:=strip_u2_active_tree hp hs hl hXR hZ hc he' hd
  have hmix : ∀ v∈W,(∃ y∈Z,ReachWithin A W v y) ∧ ∃ z∈W\Z,ReachWithin A W v z :=
    fun v hv=>active_within_has_colours hs hXR hv
  have hpos := mixed_degree_positive hmix
  have hnear : ∀ v∈W,p≤(nearOpposite A W (oppositeSet W Z v) v).card := by
    intro v hv
    have hh:=hT v hv
    change stripVertexWeight A B W Z O v=p at hh
    unfold stripVertexWeight at hh
    change ((nearOpposite A W (oppositeSet W Z v) v).card:ℤ)-(stripAllowedSet A B W Z O v).card=p at hh
    omega
  obtain ⟨y,hy,hyD⟩:=strip_tree_large_vertex hs hl hZ hp hpos hnear hE
  have h : degreeW A W y≤2*p-2 := hmax y hy
  omega
#print axioms strip_u2_active_graph


def stripG (e : ℕ) : ℕ := 2*((e+1)^2/4)


theorem stripG_prod {a b e : ℕ} (h : a+b≤e+1) : 2*a*b≤stripG e := by
  have hsq := Nat.mul_self_le_mul_self h
  have h1 : 4*a*b≤(a+b)*(a+b) := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  have h4 : a*b*4≤(e+1)^2 := by
    rw [pow_two]; exact le_trans (by nlinarith only [h1]) hsq
  have hh : a*b≤(e+1)^2/4 := (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr h4
  unfold stripG
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hh
theorem stripG_even (a : ℕ) : stripG (2*a)=2*a*(a+1) := by
  unfold stripG
  have he : (2*a+1)^2=4*(a*(a+1))+1 := by ring
  rw [he]
  have hd : (4*(a*(a+1))+1)/4=a*(a+1) := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hd]
  ring

theorem stripG_odd (a : ℕ) : stripG (2*a+1)=2*(a+1)^2 := by
  unfold stripG
  have he : (2*a+1+1)^2=4*((a+1)^2) := by ring
  rw [he]
  have hd : (4*((a+1)^2))/4=(a+1)^2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hd]


theorem stripG_gap_even_even (x y : ℕ) :
    stripG (2*x+2*y)=stripG (2*x)+stripG (2*y)+(2*x)*(2*y) := by
  rw [←Nat.mul_add,stripG_even,stripG_even,stripG_even]
  ring
theorem stripG_gap_even_odd (x y : ℕ) :
    stripG (2*x+(2*y+1))=stripG (2*x)+stripG (2*y+1)+(2*x)*(2*y+1) := by
  have h : 2*x+(2*y+1)=2*(x+y)+1 := by ring
  rw [h,stripG_odd,stripG_even,stripG_odd]
  ring
theorem stripG_gap_odd_odd (x y : ℕ) :
    stripG ((2*x+1)+(2*y+1))+1=stripG (2*x+1)+stripG (2*y+1)+(2*x+1)*(2*y+1) := by
  have h : (2*x+1)+(2*y+1)=2*(x+y+1) := by ring
  rw [h,stripG_even,stripG_odd,stripG_odd]
  ring
theorem stripG_gap (a b : ℕ) :
    stripG (a+b)+(if a%2=1 ∧ b%2=1 then 1 else 0)=stripG a+stripG b+a*b := by
  have ha := Nat.mod_add_div a 2
  have hb := Nat.mod_add_div b 2
  have hla := Nat.mod_lt a (by decide : 0<2)
  have hlb := Nat.mod_lt b (by decide : 0<2)
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha0|ha1
  · rcases (show b%2=0 ∨ b%2=1 by omega) with hb0|hb1
    · have h1 : 2*(a/2)=a := by omega
      have h2 : 2*(b/2)=b := by omega
      rw [ha0,hb0]; simp
      simpa only [h1,h2] using stripG_gap_even_even (a/2) (b/2)
    · have h1 : 2*(a/2)=a := by omega
      have h2 : 2*(b/2)+1=b := by omega
      rw [ha0,hb1]; simp
      simpa only [h1,h2] using stripG_gap_even_odd (a/2) (b/2)
  · rcases (show b%2=0 ∨ b%2=1 by omega) with hb0|hb1
    · have h1 : 2*(a/2)+1=a := by omega
      have h2 : 2*(b/2)=b := by omega
      rw [ha1,hb0]; simp
      have hh:=stripG_gap_even_odd (b/2) (a/2)
      rw [h2,h1] at hh
      simpa only [Nat.add_comm,Nat.mul_comm, Nat.add_left_comm] using hh
    · have h1 : 2*(a/2)+1=a := by omega
      have h2 : 2*(b/2)+1=b := by omega
      rw [ha1,hb1]; simp
      simpa only [h1,h2] using stripG_gap_odd_odd (a/2) (b/2)
#print axioms stripG_prod
#print axioms stripG_gap

theorem stripG_merge_credit (a b delta : ℕ) :
    stripG a+min delta a+stripG b+min delta b≤
      stripG (a+b)+min delta (a+b)+(if a=1 ∧ b=1 then 1 else 0) := by
  have hG:=stripG_gap a b
  by_cases ha : a=0
  · subst a; simp [stripG]
  by_cases hb : b=0
  · subst b; simp [stripG]
  by_cases hh : a=1 ∧ b=1
  · rcases hh with ⟨ha',hb'⟩
    subst a; subst b
    simp [stripG]
    omega
  · rw [ite_eq_right hh]
    have hM1 : min delta a≤min delta (a+b) := min_le_min_left _ (by omega)
    have hM2 : min delta b≤min delta (a+b) := min_le_min_left _ (by omega)
    have hM3 := min_le_right delta a
    have hM4 := min_le_right delta b
    have hAB : min a b+1≤a*b := by
      rcases le_total a b with h|h
      · rw [min_eq_left h]
        have hb2 : 2≤b := by omega
        have ha1 : 1≤a := by omega
        have hm:=Nat.mul_le_mul_left a hb2
        omega
      · rw [min_eq_right h]
        have ha2 : 2≤a := by omega
        have hb1 : 1≤b := by omega
        have hm:=Nat.mul_le_mul_right b ha2
        omega
    by_cases h : a%2=1 ∧ b%2=1
    · rw [ite_eq_left h] at hG
      omega
    · rw [ite_eq_right h,Nat.add_zero] at hG
      omega
#print axioms stripG_merge_credit

end WindowStructure
