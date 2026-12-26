import HubLeExceptPad
namespace HubEndpointCheck
theorem sFor_le_dminus2 {d p : ℕ} (hd : 4≤d) (hp : 2≤p) (hp' : p≤d)
    (hpar : (d*p)%2=0) (hne : (d,p)≠(4,2)) (hne' : (d,p)≠(4,3)) :
    sFor d p≤d-2 := by
  by_cases hsmall : d≤5
  · interval_cases d <;> interval_cases p <;> first | contradiction | decide +kernel
  · have hd6 : 6≤d := by omega
    let j:=d+1-p
    let q:=j/(2*p)
    let b:=strip p j
    have hsum : p+j=d+1 := by dsimp [j]; omega
    have hqj : q≤j := Nat.div_le_self _ _
    have hform : sFor d p=max (cr (2*p*j)) (j+1-q)+b-1 := rfl
    by_cases hb : b=0
    · have hcr : cr (2*p*j)≤d-1 := by
        apply (cr_le_iff _ _).2
        have hpi : (p:ℤ)+(j:ℤ)=(d:ℤ)+1 := by exact_mod_cast hsum
        have hdi : (6:ℤ)≤d := by exact_mod_cast hd6
        have h : 2*(p:ℤ)*j≤((d:ℤ)-1)*((d:ℤ)-1) := by
          nlinarith [sq_nonneg ((p:ℤ)-j),mul_nonneg (show 0≤(d:ℤ)-6 by linarith) (show 0≤(d:ℤ) by positivity)]
        exact_mod_cast (show (2*(p:ℤ)*j)≤((d-1:ℕ):ℤ)*((d-1:ℕ):ℤ) from by push_cast [Nat.cast_sub (show 1≤d by omega)]; exact h)
      have hM' : j+1-q≤d-1 := by
        by_cases hp3 : 3≤p
        · have hj1 : j+1≤d-1 := by omega
          exact le_trans (Nat.sub_le _ _) hj1
        · have hp2 : p=2 := by omega
          have hq1 : 1≤q := (Nat.le_div_iff_mul_le (by omega : 0<2*p)).2 (by omega)
          omega
      have hM : max (cr (2*p*j)) (j+1-q)≤d-1 := max_le hcr hM'
      rw [hform,hb,Nat.add_zero]
      omega
    · have hbpos : 0<b := Nat.pos_of_ne_zero hb
      obtain ⟨hp3,hj3,hj4,hqe⟩ := strip_pos_spec hbpos
      have hbB : b≤p/6+1 := strip_bound_nat p j
      have hcr : cr (2*p*j)≤j+1-q := by
        apply (cr_le_iff _ _).2
        have hqe' : q=1 := hqe
        rw [hqe',Nat.add_sub_cancel]
        exact Nat.mul_le_mul_right j (by omega : 2*p≤j)
      rw [hform,max_eq_right hcr]
      omega
#print axioms sFor_le_dminus2
end HubEndpointCheck

open Finset GraphClassRows
namespace WindowStructure
variable {n : ℕ}
def nbr (A : Fin n→Fin n→Bool) (x : Fin n) : Finset (Fin n) := univ.filter fun y=>A x y=true
theorem nbr_card (A : Fin n→Fin n→Bool) (x : Fin n) : (nbr A x).card=GraphClassRows.d A x := by
  rw [nbr,Finset.card_filter]
  rfl
def near (G : Fin n→Fin n→Bool) (x y : Fin n) : Prop :=
  x=y ∨ G x y=true ∨ ∃ z,G x z=true ∧ G z y=true
def AvoidStep (G : Fin n→Fin n→Bool) (u x y : Fin n) : Prop := x≠u ∧ y≠u ∧ G x y=true
def AvoidReach (G : Fin n→Fin n→Bool) (u x y : Fin n) : Prop := Relation.ReflTransGen (AvoidStep G u) x y
theorem reach_symm {G : Fin n→Fin n→Bool} {u x y : Fin n} (hs : ∀ x y,G x y=G y x)
    (h : AvoidReach G u x y) : AvoidReach G u y x := by
  let _ : Std.Symm (AvoidStep G u) := ⟨fun a b h=>⟨h.2.1,h.1,by rw [hs b a]; exact h.2.2⟩⟩
  exact Relation.ReflTransGen.stdSymm.symm _ _ h
theorem hub_saturated {G F : Fin n→Fin n→Bool} {u : Fin n} {d : ℕ}
    (hlG : G u u=false) (hlF : F u u=false)
    (hdis : ∀ x y,G x y=true → F x y=false)
    (hg : GraphClassRows.d G u=n-1-d) (hf : GraphClassRows.d F u=d)
    (hd : d+1≤n) :
    ∀ y, y≠u → (G u y=true ↔ F u y=false) := by
  have hU : nbr G u∪nbr F u⊆univ.erase u := by
    intro y hy
    have hne : y≠u := by
      intro he; subst y
      simp [nbr,hlG,hlF] at hy
    simp [hne]
  have hD : Disjoint (nbr G u) (nbr F u) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    simp [nbr] at hy hz
    rw [hdis u y hy] at hz
    contradiction
  have hcard : (nbr G u∪nbr F u).card=(univ.erase u).card := by
    rw [Finset.card_union_of_disjoint hD,nbr_card,nbr_card,hg,hf,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
    omega
  have hEq := Finset.eq_of_subset_of_card_le hU hcard.ge
  intro y hy
  constructor
  · exact hdis u y
  · intro h
    have hm : y∈nbr G u∪nbr F u := by rw [hEq]; simp [hy]
    simpa [nbr,h] using hm

theorem near_avoids {G : Fin n→Fin n→Bool} {u x y : Fin n}
    (hx : x≠u) (hy : y≠u) (hxu : G x u=false)
    (hnear : near G x y) : AvoidReach G u x y := by
  rcases hnear with he|h|⟨z,hxz,hzy⟩
  · subst y; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hx,hy,h⟩
  · have hzu : z≠u := by intro h; subst z; rw [hxu] at hxz; contradiction
    exact (Relation.ReflTransGen.single (r:=AvoidStep G u) ⟨hx,hzu,hxz⟩).trans (Relation.ReflTransGen.single ⟨hzu,hy,hzy⟩)

theorem all_D_connected {G F : Fin n→Fin n→Bool} {u : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false)
    (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y)
    (hn : 2*d<n) :
    ∀ x y,F u x=true → F u y=true → AvoidReach G u x y := by
  intro x y hx hy
  have hxu : x≠u := by intro he; subst x; rw [hlF u] at hx; contradiction
  have hyu : y≠u := by intro he; subst y; rw [hlF u] at hy; contradiction
  have hFxu : F x u=true := by rw [hsF x u]; exact hx
  have hFyu : F y u=true := by rw [hsF y u]; exact hy
  have hGxu : G x u=false := by
    cases h : G x u
    · rfl
    · rw [hdis x u h] at hFxu; contradiction
  have hGyu : G y u=false := by
    cases h : G y u
    · rfl
    · rw [hdis y u h] at hFyu; contradiction
  have hex : ∃ z : Fin n,F x z=false ∧ F y z=false := by
    by_contra! H
    have hsub : univ ⊆ nbr F x∪nbr F y := by
      intro z _
      have hh := H z
      cases hz : F x z <;> cases hz' : F y z <;> simp_all [nbr]
    have hcard := Finset.card_le_card hsub
    have hh := Finset.card_union_le (nbr F x) (nbr F y)
    rw [card_univ,Fintype.card_fin] at hcard
    rw [nbr_card,nbr_card,hf,hf] at hh
    omega
  obtain ⟨z,hxz,hyz⟩ := hex
  have hzu : z≠u := by intro h; subst z; rw [hFxu] at hxz; contradiction
  have h1 := near_avoids hxu hzu hGxu (hcover x z hxz)
  have h2 := near_avoids hyu hzu hGyu (hcover y z hyz)
  exact h1.trans (reach_symm hsG h2)
#print axioms hub_saturated
#print axioms all_D_connected

theorem outside_F_eq {G F : Fin n→Fin n→Bool} {u x0 o : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlF : ∀ x,F x x=false) (hdis : ∀ x y,G x y=true → F x y=false)
    (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hn : 2*d<n)
    (hx0 : F u x0=true) (hou : o≠u) (ho : ¬AvoidReach G u x0 o) :
    nbr F o=nbr F u := by
  have hSub : nbr F u⊆nbr F o := by
    intro x hx
    have hFx : F u x=true := by simpa [nbr] using hx
    have hxu : x≠u := by intro h; subst x; rw [hlF u] at hFx; contradiction
    have hxFu : F x u=true := by rw [hsF x u]; exact hFx
    have hxGu : G x u=false := by
      cases h : G x u
      · rfl
      · rw [hdis x u h] at hxFu; contradiction
    have hreach := all_D_connected hsG hsF hlF hdis hf hcover hn x0 x hx0 hFx
    by_contra H
    have hFox : F o x=false := by cases h : F o x <;> simp_all [nbr]
    have hFxo : F x o=false := by rw [hsF x o]; exact hFox
    exact ho (hreach.trans (near_avoids hxu hou hxGu (hcover x o hFxo)))
  apply (Finset.eq_of_subset_of_card_le hSub _).symm
  rw [nbr_card,nbr_card,hf,hf]

theorem component_neighbor {G : Fin n→Fin n→Bool} {u x0 x y : Fin n}
    (hx : AvoidReach G u x0 x) (hxu : x≠u) (hyu : y≠u) (hxy : G x y=true) :
    AvoidReach G u x0 y := hx.trans (Relation.ReflTransGen.single ⟨hxu,hyu,hxy⟩)

noncomputable def comp (G : Fin n→Fin n→Bool) (u x0 : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun x => x≠u ∧ AvoidReach G u x0 x

theorem comp_mem {G : Fin n→Fin n→Bool} {u x0 x : Fin n} :
    x∈comp G u x0 ↔ x≠u ∧ AvoidReach G u x0 x := by
  classical
  simp [comp]

theorem D_in_comp {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlF : ∀ x,F x x=false) (hdis : ∀ x y,G x y=true → F x y=false)
    (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hn : 2*d<n)
    (hx0 : F u x0=true) :
    nbr F u⊆comp G u x0 := by
  intro x hx
  have hFx : F u x=true := by simpa [nbr] using hx
  apply comp_mem.mpr
  exact ⟨by intro h; subst x; rw [hlF u] at hFx; contradiction,
     all_D_connected hsG hsF hlF hdis hf hcover hn x0 x hx0 hFx⟩

theorem L_F_in_comp {G F : Fin n→Fin n→Bool} {u x0 y : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlF : ∀ x,F x x=false) (hdis : ∀ x y,G x y=true → F x y=false)
    (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hn : 2*d<n)
    (hx0 : F u x0=true) (_hy : y∈comp G u x0) (hyD : F u y=false) :
    nbr F y⊆comp G u x0 := by
  intro z hz
  have hyz : F y z=true := by simpa [nbr] using hz
  have hzu : z≠u := by
    intro he; subst z
    rw [hsF y u,hyD] at hyz; contradiction
  by_contra H
  have hzr : ¬AvoidReach G u x0 z := by
    intro h; exact H (comp_mem.mpr ⟨hzu,h⟩)
  have hEq := outside_F_eq hsG hsF hlF hdis hf hcover hn hx0 hzu hzr
  have hzy : F z y=true := by rw [hsF z y]; exact hyz
  have hmem : y∈nbr F z := by simpa [nbr] using hzy
  rw [hEq] at hmem
  simp [nbr,hyD] at hmem

#print axioms outside_F_eq
#print axioms D_in_comp
#print axioms L_F_in_comp

noncomputable def outside (G : Fin n→Fin n→Bool) (u x0 : Fin n) : Finset (Fin n) :=
    (univ.erase u)\comp G u x0
theorem outside_mem {G : Fin n→Fin n→Bool} {u x0 x : Fin n} :
    x∈outside G u x0 ↔ x≠u ∧ ¬AvoidReach G u x0 x := by
  classical
  simp only [outside,mem_sdiff,mem_erase,mem_univ,and_true,comp_mem]
  tauto
theorem D_F_inside_card {G F : Fin n→Fin n→Bool} {u x0 x : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlF : ∀ x,F x x=false) (hdis : ∀ x y,G x y=true → F x y=false)
    (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hn : 2*d<n)
    (hx0 : F u x0=true) (hx : F u x=true) :
    (outside G u x0).card+1+(nbr F x∩comp G u x0).card=d := by
  classical
  let O:=outside G u x0
  let K:=comp G u x0
  have hu : u∈nbr F x := by simp [nbr,hsF x u,hx]
  have hO : O⊆nbr F x := by
    intro o ho
    have ⟨hou,hor⟩:=outside_mem.mp ho
    have he:=outside_F_eq hsG hsF hlF hdis hf hcover hn hx0 hou hor
    have hM : x∈nbr F o := by rw [he]; simp [nbr,hx]
    simpa [nbr,hsF x o] using hM
  have hK : u∉K := by simp [K,comp_mem]
  have hOu : u∉O := by simp [O,outside_mem]
  have hOD : Disjoint O (nbr F x∩K) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have hk : y∈K := (mem_inter.mp hy').2
    exact (outside_mem.mp hy).2 (comp_mem.mp hk).2
  have hEq : nbr F x=insert u (O∪(nbr F x∩K)) := by
    ext y
    simp only [mem_insert,mem_union,mem_inter]
    constructor
    · intro hy
      by_cases he : y=u
      · exact Or.inl he
      · right
        by_cases hc : y∈K
        · exact Or.inr ⟨hy,hc⟩
        · exact Or.inl (outside_mem.mpr ⟨he,fun h=>hc (comp_mem.mpr ⟨he,h⟩)⟩)
    · rintro (rfl|h|⟨h,_⟩)
      · exact hu
      · exact hO h
      · exact h
  have hcard := congrArg Finset.card hEq
  rw [nbr_card,hf,card_insert_of_notMem (by simp [hOu,hK]),card_union_of_disjoint hOD] at hcard
  change O.card+1+(nbr F x∩K).card=d
  omega

theorem L_cap {G F : Fin n→Fin n→Bool} {u x0 y : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false)
    (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hn : 2*d<n)
    (hx0 : F u x0=true) (hy : y∈comp G u x0) (hyD : F u y=false) :
    (nbr G y∩comp G u x0).card+d+1≤(comp G u x0).card := by
  classical
  let K:=comp G u x0
  have hF : nbr F y⊆K := L_F_in_comp hsG hsF hlF hdis hf hcover hn hx0 hy hyD
  have hsub : insert y ((nbr G y∩K)∪nbr F y)⊆K := by
    intro z hz
    simp only [mem_insert,mem_union,mem_inter] at hz
    rcases hz with rfl|⟨_,hz⟩|hz
    · exact hy
    · exact hz
    · exact hF hz
  have hD : Disjoint (nbr G y∩K) (nbr F y) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hg : G y z=true := by simpa [nbr] using (mem_inter.mp hz).1
    simp [nbr,hdis y z hg] at hz'
  have hny : y∉(nbr G y∩K)∪nbr F y := by simp [nbr,hlG,hlF]
  have hh := card_le_card hsub
  rw [card_insert_of_notMem hny,card_union_of_disjoint hD,nbr_card,hf] at hh
  change (nbr G y∩K).card+d+1≤K.card
  omega
#print axioms D_F_inside_card
#print axioms L_cap

theorem comp_partition_card {G : Fin n→Fin n→Bool} {u x0 : Fin n} :
    (outside G u x0).card+(comp G u x0).card+1=n := by
  classical
  have hsub : comp G u x0⊆univ.erase u := by
    intro y hy; simp [(comp_mem.mp hy).1]
  have hh := Finset.card_sdiff_add_card_eq_card hsub
  change (outside G u x0).card+(comp G u x0).card=(univ.erase u).card at hh
  rw [card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin] at hh
  have hn : 1≤n := Fin.pos u
  omega

theorem crossF_count {F : Fin n→Fin n→Bool} (S T : Finset (Fin n))
    (hF : ∀ x y,F x y=F y x) :
    (∑ x∈S,(nbr F x∩T).card)=∑ y∈T,(nbr F y∩S).card := by
  classical
  have h : ∀ x (V : Finset (Fin n)),(nbr F x∩V).card=∑ y∈V,indicator (F x y=true) := by
    intro x V
    have he : nbr F x∩V=V.filter fun y=>F x y=true := by
      ext y; simp [nbr,and_comm]
    rw [he,Finset.card_filter]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [hF x y]

theorem slot_ineq {F : Fin n→Fin n→Bool} {D L K : Finset (Fin n)} {d p r : ℕ}
    (hp0 : 1≤p) (hF : ∀ x y,F x y=F y x) (hlF : ∀ x,F x x=false)
    (hf : ∀ x,GraphClassRows.d F x=d) (hD : D.card=d) (hL : L.card=p+r)
    (hDL : Disjoint D L) (hK : K=D∪L)
    (hDF : ∀ x∈D,(nbr F x∩K).card=r)
    (hLF : ∀ y∈L,nbr F y⊆K) :
    p*(d+1-p)≤r*(2*p+r-1) := by
  classical
  have hupper : (∑ x∈D,(nbr F x∩L).card)≤d*r := by
    calc
      _≤∑ x∈D,r := by
        apply Finset.sum_le_sum
        intro x hx
        rw [←hDF x hx]
        apply card_le_card
        intro y hy
        have hh := mem_inter.mp hy
        exact mem_inter.mpr ⟨hh.1,by rw [hK]; exact mem_union_right _ hh.2⟩
      _=d*r := by simp [hD]
  have hlower : ∀ y∈L,d+1≤(nbr F y∩D).card+(p+r) := by
    intro y hy
    have hh : nbr F y=(nbr F y∩D)∪(nbr F y∩L) := by
      ext z
      simp only [mem_union,mem_inter]
      constructor
      · intro hz
        have hzK := hLF y hy hz
        rw [hK,mem_union] at hzK
        tauto
      · tauto
    have hdj : Disjoint (nbr F y∩D) (nbr F y∩L) := by
      rw [Finset.disjoint_left] at hDL ⊢
      intro z hz hz'
      exact hDL (mem_inter.mp hz).2 (mem_inter.mp hz').2
    have hh' := congrArg Finset.card hh
    rw [nbr_card,hf,card_union_of_disjoint hdj] at hh'
    have hsub : nbr F y∩L⊆L.erase y := by
      intro z hz
      have hz' := mem_inter.mp hz
      have hne : z≠y := by
        intro H; subst z
        simp [nbr,hlF] at hz'
      exact mem_erase.mpr ⟨hne,hz'.2⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem hy,hL] at hcard
    have hpos : 1≤p+r := by rw [←hL]; exact card_pos.mpr ⟨y,hy⟩
    omega
  have hs : (∑ y∈L,(d+1))≤∑ y∈L,((nbr F y∩D).card+(p+r)) :=
    Finset.sum_le_sum hlower
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hL] at hs
  have hCross := crossF_count D L hF
  rw [←hCross] at hs
  have hraw : (p+r)*(d+1)≤d*r+(p+r)*(p+r) := by nlinarith only [hs,hupper]
  by_cases h1 : d+1≤p
  · simp [Nat.sub_eq_zero_of_le h1]
  · have hp : p≤d+1 := by omega
    have hr0 : 1≤2*p+r := by omega
    have hr' : p*(d+1-p)+r≤r*(2*p+r) := by
      have hpEq : p*(d+1-p)+p*p=p*(d+1) := by
        rw [←Nat.mul_add,Nat.sub_add_cancel hp]
      nlinarith only [hraw,hpEq]
    have hrEq : r*(2*p+r-1)+r=r*(2*p+r) := by
      calc
        _=r*(2*p+r-1)+r*1 := by simp
        _=r*(2*p+r) := by rw [←Nat.mul_add,Nat.sub_add_cancel hr0]
    omega
#print axioms comp_partition_card
#print axioms crossF_count
#print axioms slot_ineq

theorem window_counts {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true) :
    let D:=nbr F u
    let K:=comp G u x0
    let L:=K\D
    let O:=outside G u x0
    let r:=d-1-O.card
    1≤r ∧ D.card=d ∧ K.card=d+p+r ∧ L.card=p+r ∧
    p*(d+1-p)≤r*(2*p+r-1) ∧
    (∀ y∈L,(nbr G y∩K).card≤p+r-1) ∧ (∀ x∈D,(nbr F x∩K).card=r) := by
  classical
  dsimp only
  let D:=nbr F u
  let K:=comp G u x0
  let L:=K\D
  let O:=outside G u x0
  let r:=d-1-O.card
  have hN : 2*d<n := by omega
  have hD : D.card=d := by dsimp [D]; rw [nbr_card,hf]
  have hDK : D⊆K := D_in_comp hsG hsF hlF hdis hf hcover hN hx0
  have hDL : Disjoint D L := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 hx
  have hK : K=D∪L := by
    ext x
    have hh : x∈D → x∈K := fun hx=>hDK hx
    simp only [L,mem_union,mem_sdiff]
    tauto
  have hFcard : ∀ x∈D,(nbr F x∩K).card=r := by
    intro x hx
    have h : F u x=true := by simpa [D,nbr] using hx
    have hh := D_F_inside_card hsG hsF hlF hdis hf hcover hN hx0 h
    change O.card+1+(nbr F x∩K).card=d at hh
    dsimp [r]; omega
  have hO : O.card+1≤d := by
    have hh := D_F_inside_card hsG hsF hlF hdis hf hcover hN hx0 hx0
    change O.card+1+(nbr F x0∩K).card=d at hh
    omega
  have hKC : K.card=d+p+r := by
    have hh := comp_partition_card (G:=G) (u:=u) (x0:=x0)
    change O.card+K.card+1=n at hh
    dsimp [r]
    omega
  have hLC : L.card=p+r := by
    have hh := congrArg Finset.card hK
    rw [card_union_of_disjoint hDL,hD,hKC] at hh
    omega
  have hLFn : ∀ y∈L,nbr F y⊆K := by
    intro y hy
    have ⟨hyK,hyD⟩:=mem_sdiff.mp hy
    have h : F u y=false := by cases hh : F u y <;> simp_all [D,nbr]
    exact L_F_in_comp hsG hsF hlF hdis hf hcover hN hx0 hyK h
  have hslot := slot_ineq (show 1≤p by omega) hsF hlF hf hD hLC hDL hK hFcard hLFn
  have hr : 1≤r := by
    by_contra! H
    have hr0 : r=0 := by omega
    rw [hr0,Nat.zero_mul] at hslot
    have hpos : 0<p*(d+1-p) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨hr,hD,hKC,hLC,hslot,?_,hFcard⟩
  intro y hy
  have ⟨hyK,hyD⟩:=mem_sdiff.mp hy
  have h : F u y=false := by cases hh : F u y <;> simp_all [D,nbr]
  have hh := L_cap hsG hsF hlG hlF hdis hf hcover hN hx0 hyK h
  change (nbr G y∩K).card+d+1≤K.card at hh
  rw [hKC] at hh
  change (nbr G y∩K).card≤p+r-1
  omega
#print axioms window_counts

theorem near_count {G F : Fin n→Fin n→Bool} {u x0 x : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hlG : ∀ x,G x x=false)
    (hsF : ∀ x y,F x y=F y x) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hn : 2*d<n)
    (hx0 : F u x0=true) (hx : F u x=true) :
    n-d-1≤∑ z∈(nbr G x∩comp G u x0),(nbr G z∩comp G u x0).card := by
  classical
  let K:=comp G u x0
  let N:=nbr G x∩K
  let B:=univ\nbr F x
  have hxu : x≠u := by intro h; subst x; rw [hlF u] at hx; contradiction
  have hxFu : F x u=true := by rw [hsF x u]; exact hx
  have hxGu : G x u=false := by
    cases h : G x u
    · rfl
    · rw [hdis x u h] at hxFu; contradiction
  have hxK : x∈K := D_in_comp hsG hsF hlF hdis hf hcover hn hx0 (by simp [nbr,hx])
  have hxr := (comp_mem.mp hxK).2
  let T:=fun z : Fin n=>insert z ((nbr G z∩K).erase x)
  have hCover : B⊆insert x (N.biUnion T) := by
    intro y hy
    have hFy : F x y=false := by simpa [B,nbr] using hy
    have hyu : y≠u := by intro h; subst y; rw [hxFu] at hFy; contradiction
    have hyK : y∈K := comp_mem.mpr ⟨hyu,hxr.trans (near_avoids hxu hyu hxGu (hcover x y hFy))⟩
    rcases hcover x y hFy with he|h|⟨z,hxz,hzy⟩
    · subst y; simp
    · have hyN : y∈N := by simp [N,nbr,h,hyK]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,hyN,mem_insert_self _ _⟩)
    · by_cases he : y=x
      · subst y; simp
      · have hzu : z≠u := by intro h; subst z; rw [hxGu] at hxz; contradiction
        have hzK : z∈K := comp_mem.mpr ⟨hzu,component_neighbor hxr hxu hzu hxz⟩
        have hzN : z∈N := by simp [N,nbr,hxz,hzK]
        have hyT : y∈T z := mem_insert_of_mem (mem_erase.mpr ⟨he,by simp [nbr,hzy,hyK]⟩)
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,hzN,hyT⟩)
  have hcardB : B.card=n-d := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,nbr_card,hf]
  have hcardT : ∀ z∈N,(T z).card=(nbr G z∩K).card := by
    intro z hz
    have hGxz : G x z=true := by simpa [nbr] using (mem_inter.mp hz).1
    have hxZ : x∈nbr G z∩K := by simp [nbr,hsG z x,hGxz,hxK]
    have hznot : z∉(nbr G z∩K).erase x := by simp [nbr,hlG]
    dsimp [T]
    rw [card_insert_of_notMem hznot,card_erase_of_mem hxZ]
    have hpos : 1≤(nbr G z∩K).card := card_pos.mpr ⟨x,hxZ⟩
    omega
  have hc := card_le_card hCover
  have hb := card_biUnion_le (s:=N) (t:=T)
  have hI := card_insert_le (s:=N.biUnion T) (a:=x)
  have hSum : (∑ z∈N,(T z).card)=∑ z∈N,(nbr G z∩K).card := sum_congr rfl hcardT
  rw [hSum] at hb
  rw [hcardB] at hc
  change n-d-1≤∑ z∈N,(nbr G z∩K).card
  omega
#print axioms near_count

noncomputable def insideEdges (G : Fin n→Fin n→Bool) (W : Finset (Fin n)) : Finset (Fin n×Fin n) :=
  (edgeSet G).filter fun e=>e.1∈W ∧ e.2∈W
def incidentEdges (G : Fin n→Fin n→Bool) (u : Fin n) : Finset (Fin n×Fin n) :=
  (edgeSet G).filter fun e=>e.1=u ∨ e.2=u
theorem edgeLabel_mem {G : Fin n→Fin n→Bool} (hs : ∀ x y,G x y=G y x)
    (hl : ∀ x,G x x=false) (x y : Fin n) :
    edgeLabel x y∈edgeSet G ↔ G x y=true := by
  rcases lt_trichotomy x y with h|rfl|h
  · simp [edgeLabel,edgeSet,min_eq_left h.le,max_eq_right h.le,h]
  · simp [edgeLabel,edgeSet,hl]
  · simp [edgeLabel,edgeSet,min_eq_right h.le,max_eq_left h.le,h,hs y x]
theorem incident_card {G : Fin n→Fin n→Bool} (hs : ∀ x y,G x y=G y x)
    (hl : ∀ x,G x x=false) (u : Fin n) :
    (incidentEdges G u).card=GraphClassRows.d G u := by
  classical
  have he : incidentEdges G u=(nbr G u).image (edgeLabel u) := by
    ext e
    rcases e with ⟨a,b⟩
    simp only [incidentEdges,mem_filter,mem_image,edgeSet,mem_univ,true_and,nbr]
    constructor
    · rintro ⟨⟨hab,hG⟩,rfl|rfl⟩
      · exact ⟨b,by simpa using hG,by simp [edgeLabel,min_eq_left hab.le,max_eq_right hab.le]⟩
      · exact ⟨a,by simpa [hs b a] using hG,by simp [edgeLabel,min_eq_right hab.le,max_eq_left hab.le]⟩
    · rintro ⟨y,hy,heq⟩
      have hGy : G u y=true := by simpa using hy
      have h := (edgeLabel_mem hs hl u y).2 hGy
      have h' : a<b ∧ G a b=true := by
        rw [heq] at h
        simpa [edgeSet] using h
      refine ⟨h',?_⟩
      rcases le_total u y with hu|hu
      · simp [edgeLabel,min_eq_left hu,max_eq_right hu] at heq
        exact Or.inl heq.1.symm
      · simp [edgeLabel,min_eq_right hu,max_eq_left hu] at heq
        exact Or.inr heq.2.symm
  rw [he,Finset.card_image_of_injOn,nbr_card]
  intro x _ y _ h
  rcases edgeLabelEq u x u y h with hh|hh
  · exact hh.2
  · exact hh.2.trans hh.1

theorem edge_partition {G : Fin n→Fin n→Bool} {u x0 : Fin n}
    (hsG : ∀ x y,G x y=G y x) (hlG : ∀ x,G x x=false) :
    (edgeSet G).card=GraphClassRows.d G u+(insideEdges G (comp G u x0)).card+
      (insideEdges G (outside G u x0)).card := by
  classical
  let K:=comp G u x0
  let O:=outside G u x0
  let E0:=incidentEdges G u
  let E1:=insideEdges G K
  let E2:=insideEdges G O
  have hK : u∉K := by simp [K,comp_mem]
  have hO : u∉O := by simp [O,outside_mem]
  have hsep : ∀ a∈K,∀ b∈O,G a b=false := by
    intro a ha b hb
    have ha' := comp_mem.mp ha
    have hb' := outside_mem.mp hb
    cases h : G a b
    · rfl
    · exact (hb'.2 (component_neighbor ha'.2 ha'.1 hb'.1 h)).elim
  have hpart : ∀ x : Fin n,x=u ∨ x∈K ∨ x∈O := by
    intro x
    by_cases h : x=u
    · exact Or.inl h
    · by_cases hr : AvoidReach G u x0 x
      · exact Or.inr (Or.inl (comp_mem.mpr ⟨h,hr⟩))
      · exact Or.inr (Or.inr (outside_mem.mpr ⟨h,hr⟩))
  have hEq : edgeSet G=(E0∪E1)∪E2 := by
    ext e
    rcases e with ⟨a,b⟩
    simp only [E0,E1,E2,incidentEdges,insideEdges,mem_filter,mem_union]
    constructor
    · intro he
      have hG : G a b=true := by simpa [edgeSet] using (mem_filter.mp he).2.2
      rcases hpart a with ha|ha|ha <;> rcases hpart b with hb|hb|hb
      · exact Or.inl (Or.inl ⟨he,Or.inl ha⟩)
      · exact Or.inl (Or.inl ⟨he,Or.inl ha⟩)
      · exact Or.inl (Or.inl ⟨he,Or.inl ha⟩)
      · exact Or.inl (Or.inl ⟨he,Or.inr hb⟩)
      · exact Or.inl (Or.inr ⟨he,ha,hb⟩)
      · rw [hsep a ha b hb] at hG; contradiction
      · exact Or.inl (Or.inl ⟨he,Or.inr hb⟩)
      · rw [hsG a b,hsep b hb a ha] at hG; contradiction
      · exact Or.inr ⟨he,ha,hb⟩
    · tauto
  have hdis01 : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro e he h1
    have hh := (mem_filter.mp he).2
    have h1' := (mem_filter.mp h1).2
    rcases hh with h|h
    · exact hK (h ▸ h1'.1)
    · exact hK (h ▸ h1'.2)
  have hdis2 : Disjoint (E0∪E1) E2 := by
    rw [Finset.disjoint_left]
    intro e he h2
    have h2' := (mem_filter.mp h2).2
    rcases mem_union.mp he with h|h
    · rcases (mem_filter.mp h).2 with h|h
      · exact hO (h ▸ h2'.1)
      · exact hO (h ▸ h2'.2)
    · exact (outside_mem.mp h2'.1).2 (comp_mem.mp (mem_filter.mp h).2.1).2
  rw [hEq,card_union_of_disjoint hdis2,card_union_of_disjoint hdis01]
  change (incidentEdges G u).card+(insideEdges G K).card+(insideEdges G O).card=_
  rw [incident_card hsG hlG]
#print axioms incident_card
#print axioms edge_partition

noncomputable def pick (K : Finset (Fin n)) : Fin K.card ↪o Fin n :=
  K.orderEmbOfFin rfl
theorem pick_mem (K : Finset (Fin n)) (i : Fin K.card) : pick K i∈K :=
  (K.orderIsoOfFin rfl i).property
theorem pick_surj (K : Finset (Fin n)) (x : Fin n) (hx : x∈K) : ∃ i,pick K i=x := by
  refine ⟨(K.orderIsoOfFin rfl).symm ⟨x,hx⟩,?_⟩
  change ((K.orderIsoOfFin rfl ((K.orderIsoOfFin rfl).symm ⟨x,hx⟩)):Fin n)=x
  rw [OrderIso.apply_symm_apply]
noncomputable def reindex (G : Fin n→Fin n→Bool) (K : Finset (Fin n)) : Fin K.card→Fin K.card→Bool :=
  fun i j=>G (pick K i) (pick K j)
theorem reindex_degree {G : Fin n→Fin n→Bool} (K : Finset (Fin n)) (i : Fin K.card) :
    GraphClassRows.d (reindex G K) i=(nbr G (pick K i)∩K).card := by
  classical
  rw [←nbr_card]
  apply Finset.card_bij (fun j _=>pick K j)
  · intro j hj
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,pick_mem K j⟩
  · intro a _ b _ h
    exact (pick K).injective h
  · intro y hy
    obtain ⟨j,hj⟩ := pick_surj K y (mem_inter.mp hy).2
    refine ⟨j,?_,hj⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change G (pick K i) (pick K j)=true
    rw [hj]
    exact (mem_filter.mp (mem_inter.mp hy).1).2
theorem reindex_edges {G : Fin n→Fin n→Bool} (K : Finset (Fin n)) :
    (edgeSet (reindex G K)).card=(insideEdges G K).card := by
  classical
  apply Finset.card_bij (fun e _=>(pick K e.1,pick K e.2))
  · intro e he
    have he' : e.1<e.2 ∧ G (pick K e.1) (pick K e.2)=true := (mem_filter.mp he).2
    have hlt : pick K e.1<pick K e.2 := (pick K).strictMono he'.1
    simp [insideEdges,edgeSet,hlt,he'.2,pick_mem]
  · intro a _ b _ h
    exact Prod.ext ((pick K).injective (congrArg Prod.fst h)) ((pick K).injective (congrArg Prod.snd h))
  · intro e he
    have he' : (e.1<e.2 ∧ G e.1 e.2=true) ∧ e.1∈K ∧ e.2∈K := by simpa [insideEdges,edgeSet] using he
    obtain ⟨i,hi⟩ := pick_surj K e.1 he'.2.1
    obtain ⟨j,hj⟩ := pick_surj K e.2 he'.2.2
    have hlt : i<j := (pick K).lt_iff_lt.mp (by rw [hi,hj]; exact he'.1.1)
    refine ⟨(i,j),?_,Prod.ext hi hj⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,hlt,?_⟩
    change G (pick K i) (pick K j)=true
    rw [hi,hj]
    exact he'.1.2
theorem sum_reindex (K : Finset (Fin n)) (f : Fin n→ℕ) :
    (∑ i : Fin K.card,f (pick K i))=∑ x∈K,f x := by
  classical
  apply Finset.sum_bij (fun i _=>pick K i)
  · intro i _; exact pick_mem K i
  · intro a _ b _ h; exact (pick K).injective h
  · intro b hb
    obtain ⟨i,hi⟩:=pick_surj K b hb
    exact ⟨i,mem_univ _,hi⟩
  · intro i _; rfl
#print axioms reindex_degree
#print axioms reindex_edges
#print axioms sum_reindex

noncomputable def back (K : Finset (Fin n)) (i0 : Fin K.card) (x : Fin n) : Fin K.card := by
  classical
  exact if h : x∈K then (K.orderIsoOfFin rfl).symm ⟨x,h⟩ else i0
theorem pick_back (K : Finset (Fin n)) (i0 : Fin K.card) (x : Fin n) (hx : x∈K) :
    pick K (back K i0 x)=x := by
  classical
  unfold back
  rw [dite_eq_left hx]
  change ((K.orderIsoOfFin rfl ((K.orderIsoOfFin rfl).symm ⟨x,hx⟩)):Fin n)=x
  rw [OrderIso.apply_symm_apply]
theorem back_pick (K : Finset (Fin n)) (i0 i : Fin K.card) :
    back K i0 (pick K i)=i := (pick K).injective (pick_back K i0 _ (pick_mem K i))

theorem lift_component_path {G : Fin n→Fin n→Bool} {u x0 x y : Fin n}
    (hs : ∀ x y,G x y=G y x) (hl : ∀ x,G x x=false)
    (i0 : Fin (comp G u x0).card)
    (hx : x∈comp G u x0) (h : AvoidReach G u x y) :
    y∈comp G u x0 ∧
    Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet (reindex G (comp G u x0)))
      (back (comp G u x0) i0 x) (back (comp G u x0) i0 y) := by
  unfold AvoidReach at h
  induction h with
  | refl => exact ⟨hx,Relation.ReflTransGen.refl⟩
  | @tail a b ha hb ih =>
    have haK := ih.1
    have hbK : b∈comp G u x0 := comp_mem.mpr ⟨hb.2.1,component_neighbor (comp_mem.mp haK).2 hb.1 hb.2.1 hb.2.2⟩
    have hs' : ∀ x y,reindex G (comp G u x0) x y=reindex G (comp G u x0) y x := by intro i j; exact hs _ _
    have hl' : ∀ x,reindex G (comp G u x0) x x=false := by intro i; exact hl _
    have he : reindex G (comp G u x0) (back (comp G u x0) i0 a) (back (comp G u x0) i0 b)=true := by
      unfold reindex
      rw [pick_back _ _ _ haK,pick_back _ _ _ hbK]
      exact hb.2.2
    exact ⟨hbK,ih.2.trans (Relation.ReflTransGen.single ((edgeLabel_mem hs' hl' _ _).2 he))⟩

theorem reindex_connected {G : Fin n→Fin n→Bool} {u x0 : Fin n}
    (hs : ∀ x y,G x y=G y x) (hl : ∀ x,G x x=false) :
    ∀ i j : Fin (comp G u x0).card,Relation.ReflTransGen
      (fun a b=>edgeLabel a b∈edgeSet (reindex G (comp G u x0))) i j := by
  intro i j
  let K:=comp G u x0
  have hi : pick K i∈K := pick_mem K i
  have hj : pick K j∈K := pick_mem K j
  have hh := (reach_symm hs (comp_mem.mp hi).2).trans (comp_mem.mp hj).2
  have h := (lift_component_path hs hl i hi hh).2
  change Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet (reindex G K))
    (back K i (pick K i)) (back K i (pick K j)) at h
  rw [back_pick,back_pick] at h
  exact h

theorem connected_edges_lower {k : ℕ} {A : Fin k→Fin k→Bool} (hk : 1≤k)
    (hconn : ∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    k-1≤(edgeSet A).card := by
  classical
  let root:Fin k:=⟨0,by omega⟩
  let W:Finset (Fin k):={root}
  obtain ⟨P,D,hP,hE⟩ := connectedPredecessors (edgeSet A) W ⟨root,by simp [W]⟩ hconn
  have hsub : (univ\W).image (fun x=>edgeLabel x (P x))⊆edgeSet A := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hE x (mem_sdiff.mp hx).2
  have hcard := card_le_card hsub
  rw [card_image_of_injOn (predecessorInjective P D W hP),Finset.card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hcard
  simpa [W] using hcard
#print axioms reindex_connected
#print axioms connected_edges_lower

theorem connected_positive {k : ℕ} {A : Fin k→Fin k→Bool}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hk : 2≤k)
    (hconn : ∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (a : Fin k) : 1≤GraphClassRows.d A a := by
  classical
  by_contra! H
  have hcard : (nbr A a).card=0 := by rw [nbr_card]; omega
  have hnone : ∀ y,A a y=false := by
    intro y
    cases h : A a y
    · rfl
    · have hh : y∈nbr A a := by simp [nbr,h]
      have hpos := card_pos.mpr ⟨y,hh⟩
      omega
  have hstay : ∀ b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b → b=a := by
    intro b h
    induction h with
    | refl => rfl
    | @tail x y hxy he ih =>
      subst x
      have he' := (edgeLabel_mem hs hl a y).1 he
      rw [hnone y] at he'
      contradiction
  let b0:Fin k:=⟨0,by omega⟩
  let b1:Fin k:=⟨1,by omega⟩
  have h0 := hstay b0 (hconn a b0)
  have h1 := hstay b1 (hconn a b1)
  have hh : b0=b1 := h0.trans h1.symm
  have he := congrArg Fin.val hh
  dsimp [b0,b1] at he
  omega
theorem reindex_D_count {F : Fin n→Fin n→Bool} (K : Finset (Fin n)) (u : Fin n)
    (hDK : nbr F u⊆K) :
    (∑ i : Fin K.card,indicator (F u (pick K i)=true))=(nbr F u).card := by
  rw [sum_reindex K (fun x=>indicator (F u x=true))]
  have h : K.filter (fun x=>F u x=true)=nbr F u := by
    ext x
    simp only [mem_filter,nbr,mem_univ,true_and]
    have hh : F u x=true → x∈K := fun hx=>hDK (mem_filter.mpr ⟨mem_univ _,hx⟩)
    tauto
  rw [←h,card_filter]
  rfl
theorem reindex_L_count {F : Fin n→Fin n→Bool} (K : Finset (Fin n)) (u : Fin n) :
    (∑ i : Fin K.card,indicator (F u (pick K i)=false))=(K\nbr F u).card := by
  rw [sum_reindex K (fun x=>indicator (F u x=false))]
  have h : K.filter (fun x=>F u x=false)=K\nbr F u := by
    ext x
    simp only [mem_filter,mem_sdiff,nbr,mem_univ,true_and]
    cases F u x <;> simp
  rw [←h,card_filter]
  rfl
theorem transfer_near_sum {G : Fin n→Fin n→Bool} (K : Finset (Fin n)) (i : Fin K.card) :
    (∑ j : Fin K.card,indicator (reindex G K i j=true)*GraphClassRows.d (reindex G K) j)=
    ∑ z∈(nbr G (pick K i)∩K),(nbr G z∩K).card := by
  classical
  simp_rw [reindex_degree]
  change (∑ j : Fin K.card,indicator (G (pick K i) (pick K j)=true)*(nbr G (pick K j)∩K).card)=_
  rw [sum_reindex K (fun z=>indicator (G (pick K i) z=true)*(nbr G z∩K).card)]
  have he : nbr G (pick K i)∩K=K.filter fun y=>G (pick K i) y=true := by
    ext y; simp [nbr,and_comm]
  rw [he,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : G (pick K i) z=true <;> simp [indicator,h]
#print axioms connected_positive
#print axioms reindex_D_count
#print axioms reindex_L_count
#print axioms transfer_near_sum

theorem cheap_window_has_hub_or_leaf {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hpar : (d*p)%2=0)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (hu : GraphClassRows.d G u=d+p-1)
    (hcheap : (edgeSet G).card+2*d+3≤2*n+HubEndpointCheck.sFor d p) :
    let K:=comp G u x0
    let r:=d-1-(outside G u x0).card
    let m:=(insideEdges G K).card+2-K.card
    let A:=reindex G K
    (d,p,m,r)=(4,3,2,1) ∨
    ∃ i : Fin K.card,F u (pick K i)=true ∧
      (GraphClassRows.d A i=1 ∨ m+r<GraphClassRows.d A i) := by
  classical
  dsimp only
  let K:=comp G u x0
  let D:=nbr F u
  let L:=K\D
  let O:=outside G u x0
  let r:=d-1-O.card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let isD : Fin K.card→Bool := fun i=>F u (pick K i)
  change (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,isD i=true ∧ (GraphClassRows.d A i=1 ∨ m+r<GraphClassRows.d A i)
  have hN : 2*d<n := by omega
  obtain ⟨hr,hDC,hKC,hLC,hslot,hLCap,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change 1≤r at hr
  change D.card=d at hDC
  change K.card=d+p+r at hKC
  change L.card=p+r at hLC
  change p*(d+1-p)≤r*(2*p+r-1) at hslot
  change ∀ y∈L,(nbr G y∩K).card≤p+r-1 at hLCap
  have hKpos : 2≤K.card := by omega
  have hconn : ∀ i j,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) i j := reindex_connected hsG hlG
  have hsA : ∀ i j,A i j=A j i := by intro i j; exact hsG _ _
  have hlA : ∀ i,A i i=false := by intro i; exact hlG _
  have hE : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow := connected_edges_lower (show 1≤K.card by omega) hconn
  have hmpos : 1≤m := by dsimp [m]; omega
  have he : (edgeSet A).card+2=d+(p+r)+m := by dsimp [m]; omega
  have hpart := edge_partition (u:=u) (x0:=x0) hsG hlG
  change (edgeSet G).card=GraphClassRows.d G u+(insideEdges G K).card+(insideEdges G O).card at hpart
  have hS : m+r≤HubEndpointCheck.sFor d p := by dsimp [m]; omega
  have hDK : D⊆K := D_in_comp hsG hsF hlF hdis hf hcover hN hx0
  have hD : ∑ i,indicator (isD i=true)=d := by
    dsimp [isD]
    exact (reindex_D_count K u hDK).trans hDC
  have hL : ∑ i,indicator (isD i=false)=p+r := by
    dsimp [isD]
    exact (reindex_L_count K u).trans hLC
  have hNeed : ∀ i,isD i=true → d+p-1≤∑ j,indicator (A i j=true)*GraphClassRows.d A j := by
    intro i hi
    have h := near_count hsG hlG hsF hlF hdis hf hcover hN hx0 hi
    change n-d-1≤∑ z∈(nbr G (pick K i)∩K),(nbr G z∩K).card at h
    rw [←transfer_near_sum K i] at h
    change _≤∑ j,indicator (A i j=true)*GraphClassRows.d A j
    have heq : n-d-1=d+p-1 := by omega
    simpa [heq] using h
  have hpos : ∀ i,1≤GraphClassRows.d A i := connected_positive hsA hlA hKpos hconn
  by_cases hExc : (d,p,m,r)=(4,3,2,1)
  · exact Or.inl hExc
  · right
    by_contra! H
    have hDeg : ∀ i, if isD i then 2≤GraphClassRows.d A i ∧ GraphClassRows.d A i≤m+r else
      1≤GraphClassRows.d A i ∧ GraphClassRows.d A i≤p+r-1 := by
      intro i
      cases hi : isD i
      · simp only [Bool.false_eq_true,ite_false]
        have hMem : pick K i∈L := by
          apply mem_sdiff.mpr
          refine ⟨pick_mem K i,?_⟩
          dsimp [isD] at hi
          simp [D,nbr,hi]
        exact ⟨hpos i,by rw [show GraphClassRows.d A i=(nbr G (pick K i)∩K).card from reindex_degree K i]; exact hLCap _ hMem⟩
      · simp only [ite_true]
        have h := H i hi
        exact ⟨by have hh := hpos i; omega,by omega⟩
    exact HubIntegrated.hub_le_no_exceptPad hd hp hp' hpar hr hmpos hS hslot (le_refl _) hExc
      (Or.inl rfl) A isD hlA hsA hconn he hD hL hDeg hNeed
#print axioms cheap_window_has_hub_or_leaf
end WindowStructure

namespace HubEndpointCheck
theorem sFor_le_dminus1 {d p : ℕ} (hd : 4≤d) (hp : 2≤p) (hp' : p≤d) :
    sFor d p≤d-1 := by
  let j:=d+1-p
  let q:=j/(2*p)
  let b:=strip p j
  have hsum : p+j=d+1 := by dsimp [j]; omega
  have hqj : q≤j := Nat.div_le_self _ _
  have hform : sFor d p=max (cr (2*p*j)) (j+1-q)+b-1 := rfl
  by_cases hb : b=0
  · have hcr : cr (2*p*j)≤d := by
      apply (cr_le_iff _ _).2
      have hh : 2*p*j≤d*d := by
        have hpi : (p:ℤ)+(j:ℤ)=(d:ℤ)+1 := by exact_mod_cast hsum
        have hdi : (4:ℤ)≤d := by exact_mod_cast hd
        have h : 2*(p:ℤ)*j≤(d:ℤ)*d := by
          nlinarith [sq_nonneg ((p:ℤ)-j),mul_nonneg (show 0≤(d:ℤ)-4 by linarith) (show 0≤(d:ℤ) by positivity)]
        exact_mod_cast h
      exact hh
    have hj1 : j+1≤d := by omega
    have hM : max (cr (2*p*j)) (j+1-q)≤d := max_le hcr (le_trans (Nat.sub_le _ _) hj1)
    rw [hform,hb,Nat.add_zero]
    omega
  · have hbpos : 0<b := Nat.pos_of_ne_zero hb
    obtain ⟨hp3,hj3,hj4,hqe⟩ := strip_pos_spec hbpos
    have hbB : b≤p/6+1 := strip_bound_nat p j
    have hcr : cr (2*p*j)≤j+1-q := by
      apply (cr_le_iff _ _).2
      have hqe' : q=1 := hqe
      rw [hqe',Nat.add_sub_cancel]
      exact Nat.mul_le_mul_right j (by omega : 2*p≤j)
    rw [hform,max_eq_right hcr]
    omega
#print axioms sFor_le_dminus1
end HubEndpointCheck


namespace WindowStructure
theorem leaf_to_high {k d p m r : ℕ} {A : Fin k→Fin k→Bool} {isD : Fin k→Bool}
    (hp : 2≤p) (hr : r<d) (hS : m+r≤d-1)
    (hL : ∀ y,isD y=false → GraphClassRows.d A y≤p+r-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ y,indicator (A x y=true)*GraphClassRows.d A y)
    (i : Fin k) (hi : isD i=true) (hleaf : GraphClassRows.d A i=1) :
    ∃ j,isD j=true ∧ m+r<GraphClassRows.d A j := by
  classical
  have hh : (nbr A i).card=1 := (nbr_card A i).trans hleaf
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hh
  have hn : (∑ y,indicator (A i y=true)*GraphClassRows.d A y)=GraphClassRows.d A j := by
    have h : (∑ y∈nbr A i,GraphClassRows.d A y)=∑ y,indicator (A i y=true)*GraphClassRows.d A y := by
      rw [nbr,sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases H : A i y=true <;> simp [indicator,H]
    rw [hj,sum_singleton] at h
    exact h.symm
  have h := hNeed i hi
  rw [hn] at h
  have hD : isD j=true := by
    cases he : isD j
    · have hcap := hL j he
      omega
    · rfl
  exact ⟨j,hD,by omega⟩

theorem cheap_window_has_high_D {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hpar : (d*p)%2=0)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (hu : GraphClassRows.d G u=d+p-1)
    (hcheap : (edgeSet G).card+2*d+3≤2*n+HubEndpointCheck.sFor d p) :
    let K:=comp G u x0
    let r:=d-1-(outside G u x0).card
    let m:=(insideEdges G K).card+2-K.card
    let A:=reindex G K
    (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,F u (pick K i)=true ∧ m+r<GraphClassRows.d A i := by
  classical
  dsimp only
  let K:=comp G u x0
  let L:=K\nbr F u
  let O:=outside G u x0
  let r:=d-1-O.card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let isD:Fin K.card→Bool:=fun i=>F u (pick K i)
  change (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,isD i=true ∧ m+r<GraphClassRows.d A i
  have hN : 2*d<n := by omega
  obtain ⟨hr,_,hKC,_,_,hLCap,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change 1≤r at hr
  change K.card=d+p+r at hKC
  change ∀ y∈L,(nbr G y∩K).card≤p+r-1 at hLCap
  have hpart := edge_partition (u:=u) (x0:=x0) hsG hlG
  change (edgeSet G).card=GraphClassRows.d G u+(insideEdges G K).card+(insideEdges G O).card at hpart
  have hlow : K.card-1≤(insideEdges G K).card := by
    rw [←reindex_edges (G:=G) K]
    exact connected_edges_lower (by omega) (reindex_connected hsG hlG)
  have hS : m+r≤HubEndpointCheck.sFor d p := by dsimp [m]; omega
  have hSd := le_trans hS (HubEndpointCheck.sFor_le_dminus1 hd hp hp')
  have hL : ∀ y,isD y=false → GraphClassRows.d A y≤p+r-1 := by
    intro y hy
    have hm : pick K y∈L := by
      apply mem_sdiff.mpr
      refine ⟨pick_mem K y,?_⟩
      dsimp [isD] at hy
      simp [nbr,hy]
    rw [show GraphClassRows.d A y=(nbr G (pick K y)∩K).card from reindex_degree K y]
    exact hLCap _ hm
  have hNeed : ∀ i,isD i=true → d+p-1≤∑ j,indicator (A i j=true)*GraphClassRows.d A j := by
    intro i hi
    have h := near_count hsG hlG hsF hlF hdis hf hcover hN hx0 hi
    change n-d-1≤∑ z∈(nbr G (pick K i)∩K),(nbr G z∩K).card at h
    rw [←transfer_near_sum K i] at h
    change _≤∑ j,indicator (A i j=true)*GraphClassRows.d A j
    have heq : n-d-1=d+p-1 := by omega
    simpa [heq] using h
  have h := cheap_window_has_hub_or_leaf hd hp hp' hn hpar hsG hsF hlG hlF hdis hf hcover hx0 hu hcheap
  change (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,isD i=true ∧ (GraphClassRows.d A i=1 ∨ m+r<GraphClassRows.d A i) at h
  rcases h with h|⟨i,hi,hleaf|hhigh⟩
  · exact Or.inl h
  · right
    exact leaf_to_high hp (show r<d by dsimp [r]; omega) hSd hL hNeed i hi hleaf
  · exact Or.inr ⟨i,hi,hhigh⟩
#print axioms leaf_to_high
#print axioms cheap_window_has_high_D

theorem high_D_all_D_adj {k d p m r : ℕ} {A B : Fin k→Fin k→Bool} {isD : Fin k→Bool}
    (hp : 2≤p) (hk : k=d+p+r)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hB : ∀ x,isD x=true → GraphClassRows.d B x=r)
    (hcover : ∀ x y,isD x=true → B x y=false → near A x y)
    (he : (edgeSet A).card+2=k+m) {b : Fin k}
    (hbhigh : m+r<GraphClassRows.d A b) :
    ∀ x,isD x=true → x≠b → A b x=true := by
  classical
  intro x hx hxb
  by_contra H
  have hbx : A b x=false := by cases h : A b x <;> simp_all
  have hxb' : A x b=false := by rw [hs x b]; exact hbx
  let W:=comp A b x
  let C:=(univ\nbr B x).erase b
  have hsub : C⊆W := by
    intro y hy
    have hy' := mem_erase.mp hy
    have hBxy : B x y=false := by simpa [nbr] using (mem_sdiff.mp hy'.2).2
    exact comp_mem.mpr ⟨hy'.1,near_avoids hxb hy'.1 hxb' (hcover x y hx hBxy)⟩
  have hcardC : k-r-1≤C.card := by
    have hcomp : (univ\nbr B x).card=k-r := by
      rw [Finset.card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,nbr_card,hB x hx]
    dsimp [C]
    by_cases hb : b∈univ\nbr B x
    · rw [card_erase_of_mem hb,hcomp]
    · rw [erase_eq_of_notMem hb,hcomp]; omega
  have hW : k-r-1≤W.card := le_trans hcardC (card_le_card hsub)
  have hWpos : 1≤W.card := by omega
  have hEd : W.card-1≤(insideEdges A W).card := by
    rw [←reindex_edges (G:=A) W]
    exact connected_edges_lower hWpos (reindex_connected hs hl)
  have hD : Disjoint (insideEdges A W) (incidentEdges A b) := by
    rw [Finset.disjoint_left]
    intro e he hInc
    have hw := (mem_filter.mp he).2
    have hc := (mem_filter.mp hInc).2
    rcases hc with h|h
    · exact (comp_mem.mp hw.1).1 h
    · exact (comp_mem.mp hw.2).1 h
  have hEsub : insideEdges A W∪incidentEdges A b⊆edgeSet A := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hE := card_le_card hEsub
  rw [card_union_of_disjoint hD,incident_card hs hl] at hE
  omega
#print axioms high_D_all_D_adj

theorem local_F_degree {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d : ℕ}
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlF : ∀ x,F x x=false) (hdis : ∀ x y,G x y=true → F x y=false)
    (hf : ∀ x,GraphClassRows.d F x=d) (hcover : ∀ x y,F x y=false → near G x y)
    (hn : 2*d<n) (hx0 : F u x0=true) (i : Fin (comp G u x0).card)
    (hi : F u (pick (comp G u x0) i)=true) :
    GraphClassRows.d (reindex F (comp G u x0)) i=d-1-(outside G u x0).card := by
  rw [reindex_degree]
  have hh := D_F_inside_card hsG hsF hlF hdis hf hcover hn hx0 hi
  omega

theorem local_D_near {G F : Fin n→Fin n→Bool} {u x0 : Fin n}
    (hsF : ∀ x y,F x y=F y x)
    (hdis : ∀ x y,G x y=true → F x y=false) (hcover : ∀ x y,F x y=false → near G x y)
    (i j : Fin (comp G u x0).card)
    (hi : F u (pick (comp G u x0) i)=true)
    (hij : reindex F (comp G u x0) i j=false) :
    near (reindex G (comp G u x0)) i j := by
  let K:=comp G u x0
  let x:=pick K i
  let y:=pick K j
  have hxK : x∈K := pick_mem K i
  have hyK : y∈K := pick_mem K j
  have hxFu : F x u=true := by rw [hsF x u]; exact hi
  have hxGu : G x u=false := by
    cases h : G x u
    · rfl
    · rw [hdis x u h] at hxFu; contradiction
  have hxy : F x y=false := hij
  rcases hcover x y hxy with he|he|⟨z,hxz,hzy⟩
  · exact Or.inl ((pick K).injective he)
  · exact Or.inr (Or.inl he)
  · have hzu : z≠u := by intro h; subst z; rw [hxGu] at hxz; contradiction
    have ⟨hxu,hxr⟩ := comp_mem.mp hxK
    have hzK : z∈K := comp_mem.mpr ⟨hzu,component_neighbor hxr hxu hzu hxz⟩
    obtain ⟨k,hk⟩:=pick_surj K z hzK
    right; right
    refine ⟨k,?_,?_⟩
    · change G x (pick K k)=true
      rw [hk]; exact hxz
    · change G (pick K k) y=true
      rw [hk]; exact hzy

theorem cheap_window_high_D_complete {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hpar : (d*p)%2=0)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (hu : GraphClassRows.d G u=d+p-1)
    (hcheap : (edgeSet G).card+2*d+3≤2*n+HubEndpointCheck.sFor d p) :
    let K:=comp G u x0
    let r:=d-1-(outside G u x0).card
    let m:=(insideEdges G K).card+2-K.card
    let A:=reindex G K
    (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,F u (pick K i)=true ∧ m+r<GraphClassRows.d A i ∧
      ∀ j,F u (pick K j)=true → j≠i → A i j=true := by
  classical
  dsimp only
  let K:=comp G u x0
  let r:=d-1-(outside G u x0).card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let B:=reindex F K
  let isD:Fin K.card→Bool:=fun i=>F u (pick K i)
  change (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,isD i=true ∧ m+r<GraphClassRows.d A i ∧
      ∀ j,isD j=true → j≠i → A i j=true
  have hN : 2*d<n := by omega
  obtain ⟨_,_,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hconn := reindex_connected (u:=u) (x0:=x0) hsG hlG
  have heA : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow : K.card-1≤(edgeSet A).card := connected_edges_lower (by omega) hconn
  have he : (edgeSet A).card+2=K.card+m := by dsimp [m]; omega
  have hB : ∀ x,isD x=true → GraphClassRows.d B x=r := fun i hi=>local_F_degree hsG hsF hlF hdis hf hcover hN hx0 i hi
  have hnear : ∀ x y,isD x=true → B x y=false → near A x y := fun i j hi hj=>local_D_near hsF hdis hcover i j hi hj
  have H := cheap_window_has_high_D hd hp hp' hn hpar hsG hsF hlG hlF hdis hf hcover hx0 hu hcheap
  change (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,isD i=true ∧ m+r<GraphClassRows.d A i at H
  rcases H with H|⟨i,hi,hdeg⟩
  · exact Or.inl H
  · exact Or.inr ⟨i,hi,hdeg,high_D_all_D_adj hp hKC (fun _ _=>hsG _ _) (fun _=>hlG _) hB hnear he hdeg⟩
#print axioms local_F_degree
#print axioms local_D_near
#print axioms cheap_window_high_D_complete

noncomputable def roots (A : Fin n→Fin n→Bool) (b : Fin n) (D : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (D.erase b).filter fun x=>∀ y∈D.erase b,AvoidReach A b x y → x≤y

theorem root_exists {A : Fin n→Fin n→Bool} {b x : Fin n} {D : Finset (Fin n)}
    (_hs : ∀ x y,A x y=A y x) (hx : x∈D.erase b) :
    ∃ q∈roots A b D,AvoidReach A b x q := by
  classical
  let S:=(D.erase b).filter fun y=>AvoidReach A b x y
  have hS : S.Nonempty := ⟨x,mem_filter.mpr ⟨hx,Relation.ReflTransGen.refl⟩⟩
  let q:=S.min' hS
  have hq : q∈S := min'_mem S hS
  have ⟨hqD,hxq⟩:=mem_filter.mp hq
  refine ⟨q,mem_filter.mpr ⟨hqD,?_⟩,hxq⟩
  intro y hy hqy
  have hyS : y∈S := mem_filter.mpr ⟨hy,hxq.trans hqy⟩
  exact min'_le S y hyS

theorem root_sep {A : Fin n→Fin n→Bool} {b x y : Fin n} {D : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hx : x∈roots A b D) (hy : y∈roots A b D)
    (hxy : AvoidReach A b x y) : x=y := by
  classical
  have ⟨hxD,hxm⟩:=mem_filter.mp hx
  have ⟨hyD,hym⟩:=mem_filter.mp hy
  exact le_antisymm (hxm y hyD hxy) (hym x hxD (reach_symm hs hxy))

theorem near_symm {A : Fin n→Fin n→Bool} {x y : Fin n} (hs : ∀ x y,A x y=A y x)
    (h : near A x y) : near A y x := by
  rcases h with h|h|⟨z,hxz,hzy⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl (by rw [hs y x]; exact h))
  · exact Or.inr (Or.inr ⟨z,by rw [hs y z]; exact hzy,by rw [hs z x]; exact hxz⟩)

noncomputable def nonnbr (A : Fin n→Fin n→Bool) (b : Fin n) : Finset (Fin n) :=
  (univ.erase b)\nbr A b

theorem root_R_lower {A B : Fin n→Fin n→Bool} {b q : Fin n} {D : Finset (Fin n)} {r : ℕ}
    (hs : ∀ x y,A x y=A y x)
    (hB : ∀ x∈D,GraphClassRows.d B x=r)
    (hcover : ∀ x y,x∈D → B x y=false → near A x y)
    (hq : q∈D.erase b) :
    (nonnbr A b).card-r≤(nonnbr A b∩comp A b q).card := by
  classical
  let R:=nonnbr A b
  have hqD := (mem_erase.mp hq).2
  have hqb := (mem_erase.mp hq).1
  have hsub : R\nbr B q⊆R∩comp A b q := by
    intro y hy
    have ⟨hyR,hyB⟩ := mem_sdiff.mp hy
    have hyR' := mem_sdiff.mp hyR
    have hyb := (mem_erase.mp hyR'.1).1
    have hAby : A b y=false := by simpa [nbr] using hyR'.2
    have hAyb : A y b=false := by rw [hs y b]; exact hAby
    have hBqy : B q y=false := by simpa [nbr] using hyB
    have hry := reach_symm hs (near_avoids hyb hqb hAyb (near_symm hs (hcover q y hqD hBqy)))
    exact mem_inter.mpr ⟨hyR,comp_mem.mpr ⟨hyb,hry⟩⟩
  have hcard := card_le_card hsub
  rw [Finset.card_sdiff] at hcard
  have hcap : (nbr B q∩R).card≤r := by
    have h := card_le_card (inter_subset_left : nbr B q∩R⊆nbr B q)
    rw [nbr_card,hB q hqD] at h
    exact h
  change R.card-r≤(R∩comp A b q).card
  omega

theorem root_R_count {A B : Fin n→Fin n→Bool} {b : Fin n} {D : Finset (Fin n)} {r : ℕ}
    (hs : ∀ x y,A x y=A y x)
    (hB : ∀ x∈D,GraphClassRows.d B x=r)
    (hcover : ∀ x y,x∈D → B x y=false → near A x y) :
    (roots A b D).card*((nonnbr A b).card-r)≤(nonnbr A b).card := by
  classical
  let Q:=roots A b D
  let R:=nonnbr A b
  let S:=fun q=>R∩comp A b q
  have hdis : (↑Q : Set (Fin n)).PairwiseDisjoint S := by
    intro x hx y hy hne
    change Disjoint (S x) (S y)
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hxz := (comp_mem.mp (mem_inter.mp hz).2).2
    have hyz := (comp_mem.mp (mem_inter.mp hz').2).2
    exact hne (root_sep hs hx hy (hxz.trans (reach_symm hs hyz)))
  have hsub : Q.biUnion S⊆R := by
    intro y hy
    obtain ⟨q,_,hq⟩:=mem_biUnion.mp hy
    exact (mem_inter.mp hq).1
  have hsum : Q.card*(R.card-r)≤∑ q∈Q,(S q).card := by
    rw [←Nat.nsmul_eq_mul,←Finset.sum_const]
    apply sum_le_sum
    intro q hq
    exact root_R_lower hs hB hcover (mem_filter.mp hq).1
  rw [←card_biUnion hdis] at hsum
  exact le_trans hsum (card_le_card hsub)
#print axioms root_exists
#print axioms root_sep
#print axioms root_R_lower
#print axioms root_R_count

theorem reachable_neighbor {A : Fin n→Fin n→Bool} {b x : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (h : Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) b x)
    (hx : x≠b) :
    ∃ y∈nbr A b,AvoidReach A b y x := by
  induction h with
  | refl => exact (hx rfl).elim
  | @tail a c ha he ih =>
    have hac := (edgeLabel_mem hs hl a c).1 he
    by_cases hab : a=b
    · subst a
      exact ⟨c,mem_filter.mpr ⟨mem_univ _,hac⟩,Relation.ReflTransGen.refl⟩
    · obtain ⟨y,hy,hya⟩ := ih hab
      exact ⟨y,hy,hya.trans (Relation.ReflTransGen.single ⟨hab,hx,hac⟩)⟩

theorem avoid_to_inside {A : Fin n→Fin n→Bool} {b x y : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (h : AvoidReach A b x y) :
    Relation.ReflTransGen (fun a c=>edgeLabel a c∈insideEdges A (univ.erase b)) x y := by
  classical
  apply Relation.ReflTransGen.mono (r:=AvoidStep A b) _ x y h
  intro a c h'
  apply mem_filter.mpr
  refine ⟨(edgeLabel_mem hs hl a c).2 h'.2.2,?_⟩
  rcases le_total a c with hle|hle
  · simp [edgeLabel,min_eq_left hle,max_eq_right hle,h'.1,h'.2.1]
  · simp [edgeLabel,min_eq_right hle,max_eq_left hle,h'.1,h'.2.1]

theorem root_forest_lower (E : Finset (Fin n×Fin n)) (W : Finset (Fin n))
    (hreach : ∀ x,∃ y∈W,Relation.ReflTransGen (fun a b=>edgeLabel a b∈E) x y) :
    n-W.card≤E.card := by
  classical
  have hpath (x : Fin n) : ∃ r,toW E W r x := by
    obtain ⟨y,hy,hxy⟩ := hreach x
    exact pathToW E W x y hy hxy
  let D (x:Fin n):=Nat.find (hpath x)
  have hspec (x : Fin n) : toW E W (D x) x := Nat.find_spec (hpath x)
  have hex (x:Fin n) : ∃ y,x∉W→D y<D x ∧ edgeLabel x y∈E := by
    by_cases hx : x∈W
    · exact ⟨x,fun hn=>(hn hx).elim⟩
    · have hp:=hspec x
      cases hd : D x with
      | zero => rw [hd] at hp; exact (hx hp).elim
      | succ r =>
        rw [hd] at hp
        obtain ⟨y,he,hy⟩:=hp
        have hmin : D y≤r := Nat.find_min' (hpath y) hy
        exact ⟨y,fun _=>⟨by omega,he⟩⟩
  choose P hp using hex
  have hP : ∀ x,x∉W→D (P x)<D x := fun x hx=>(hp x hx).1
  have hsub : (univ\W).image (fun x=>edgeLabel x (P x))⊆E := by
    intro e he
    obtain ⟨x,hx,rfl⟩:=mem_image.mp he
    exact (hp x (mem_sdiff.mp hx).2).2
  have hc := card_le_card hsub
  rw [card_image_of_injOn (predecessorInjective P D W hP),Finset.card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at hc
  exact hc

theorem root_edge_count {A : Fin n→Fin n→Bool} {b : Fin n} {D : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hconn : ∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    n≤(insideEdges A (univ.erase b)).card+1+(nbr A b\D.erase b).card+(roots A b D).card := by
  classical
  let E:=insideEdges A (univ.erase b)
  let P:=nbr A b\D.erase b
  let Q:=roots A b D
  let W:=insert b (P∪Q)
  have hpath : ∀ x,∃ y∈W,Relation.ReflTransGen (fun a c=>edgeLabel a c∈E) x y := by
    intro x
    by_cases hxb : x=b
    · subst x; exact ⟨b,mem_insert_self _ _,Relation.ReflTransGen.refl⟩
    · obtain ⟨y,hy,hyx⟩ := reachable_neighbor hs hl (hconn b x) hxb
      by_cases hyD : y∈D.erase b
      · obtain ⟨q,hq,hyq⟩:=root_exists hs hyD
        exact ⟨q,mem_insert_of_mem (mem_union_right _ hq),avoid_to_inside hs hl ((reach_symm hs hyx).trans hyq)⟩
      · exact ⟨y,mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨hy,hyD⟩)),avoid_to_inside hs hl (reach_symm hs hyx)⟩
  have hE := root_forest_lower E W hpath
  have hW : W.card≤1+P.card+Q.card := by
    have h1 := card_insert_le (s:=P∪Q) (a:=b)
    have h2 := card_union_le P Q
    dsimp [W]; omega
  have hNW : W.card≤n := by
    have hh := card_le_card (subset_univ W)
    simpa using hh
  change n≤E.card+1+P.card+Q.card
  omega
#print axioms reachable_neighbor
#print axioms avoid_to_inside
#print axioms root_forest_lower
#print axioms root_edge_count

theorem lemmaA_transfer {k d p m r : ℕ} {A B : Fin k→Fin k→Bool} {D : Finset (Fin k)} {b : Fin k}
    (hk : k=d+p+r) (hb : b∈D) (hD : D.card=d)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hlB : ∀ x,B x x=false) (hdis : ∀ x y,A x y=true → B x y=false)
    (hB : ∀ x∈D,GraphClassRows.d B x=r)
    (hcover : ∀ x y,x∈D → B x y=false → near A x y)
    (hconn : ∀ a b,Relation.ReflTransGen (fun x y=>edgeLabel x y∈edgeSet A) a b)
    (hAdj : ∀ x∈D.erase b,A b x=true)
    (he : (edgeSet A).card+2=k+m) :
    GraphClassRows.d A b=d+p-1 ∨ d-1≤m+r := by
  classical
  let R:=nonnbr A b
  let t:=R.card
  let Q:=roots A b D
  let q:=Q.card
  let P:=nbr A b\D.erase b
  let E:=insideEdges A (univ.erase b)
  have hN : nbr A b⊆univ.erase b := by
    intro x hx
    have h : A b x=true := (mem_filter.mp hx).2
    have hne : x≠b := by intro he; subst x; rw [hl] at h; contradiction
    simp [hne]
  have hT : t+GraphClassRows.d A b+1=k := by
    have hh:=Finset.card_sdiff_add_card_eq_card hN
    change R.card+(nbr A b).card=(univ.erase b).card at hh
    rw [nbr_card,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin] at hh
    have hkp : 1≤k := Fin.pos b
    dsimp [t]; omega
  have hBR : nbr B b⊆R := by
    intro x hx
    have hBx : B b x=true := (mem_filter.mp hx).2
    have hxb : x≠b := by intro he; subst x; rw [hlB] at hBx; contradiction
    have hAx : A b x=false := by
      cases h : A b x
      · rfl
      · rw [hdis b x h] at hBx; contradiction
    exact mem_sdiff.mpr ⟨by simp [hxb],by simp [nbr,hAx]⟩
  have hrt : r≤t := by
    have hh:=card_le_card hBR
    rw [nbr_card,hB b hb] at hh
    exact hh
  by_cases H : t=r
  · left; omega
  · right
    have htr : r<t := lt_of_le_of_ne hrt (Ne.symm H)
    have hQ := root_R_count hs hB hcover (b:=b)
    change q*(t-r)≤t at hQ
    have hqr : q≤r+1 := by
      by_contra! h
      let a:=t-r
      have ha : 1≤a := by dsimp [a]; omega
      have ht : t=r+a := by dsimp [a]; omega
      have hmul : (r+2)*a≤q*a := Nat.mul_le_mul_right a (by omega)
      have hQa : q*a≤t := hQ
      have hh := Nat.mul_le_mul_left (r+1) ha
      nlinarith only [ht,hmul,hQa,hh,ha]
    have hDsub : D.erase b⊆nbr A b := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,hAdj x hx⟩
    have hP := Finset.card_sdiff_add_card_eq_card hDsub
    change P.card+(D.erase b).card=(nbr A b).card at hP
    rw [card_erase_of_mem hb,hD,nbr_card] at hP
    have hEdge := root_edge_count (b:=b) (D:=D) hs hl hconn
    change k≤E.card+1+P.card+q at hEdge
    have hdisE : Disjoint E (incidentEdges A b) := by
      rw [Finset.disjoint_left]
      intro e he hInc
      have hE1 := (mem_filter.mp he).2
      have hI := (mem_filter.mp hInc).2
      rcases hI with h|h
      · exact (mem_erase.mp hE1.1).1 h
      · exact (mem_erase.mp hE1.2).1 h
    have hsub : E∪incidentEdges A b⊆edgeSet A := by
      intro e he
      rcases mem_union.mp he with h|h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    have hu:=card_le_card hsub
    rw [card_union_of_disjoint hdisE,incident_card hs hl] at hu
    omega
#print axioms lemmaA_transfer

theorem cheap_window_full_second_hub {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hpar : (d*p)%2=0)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (hu : GraphClassRows.d G u=d+p-1)
    (hcheap : (edgeSet G).card+2*d+3≤2*n+HubEndpointCheck.sFor d p) :
    let K:=comp G u x0
    let r:=d-1-(outside G u x0).card
    let m:=(insideEdges G K).card+2-K.card
    let A:=reindex G K
    (d,p,m,r)=(4,3,2,1) ∨ d-1≤m+r ∨
      ∃ i : Fin K.card,F u (pick K i)=true ∧ GraphClassRows.d A i=d+p-1 ∧
        ∀ j,F u (pick K j)=true → j≠i → A i j=true := by
  classical
  dsimp only
  let K:=comp G u x0
  let r:=d-1-(outside G u x0).card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let B:=reindex F K
  let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
  have hN : 2*d<n := by omega
  obtain ⟨_,hdC,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hDK : nbr F u⊆K := D_in_comp hsG hsF hlF hdis hf hcover hN hx0
  have hD : D.card=d := by
    change (univ.filter (fun i : Fin K.card=>F u (pick K i)=true)).card=d
    rw [card_filter]
    exact (reindex_D_count K u hDK).trans hdC
  have hconn := reindex_connected (u:=u) (x0:=x0) hsG hlG
  have heA : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow : K.card-1≤(edgeSet A).card := connected_edges_lower (by omega) hconn
  have he : (edgeSet A).card+2=K.card+m := by dsimp [m]; omega
  have hB : ∀ x∈D,GraphClassRows.d B x=r := fun i hi=>local_F_degree hsG hsF hlF hdis hf hcover hN hx0 i (mem_filter.mp hi).2
  have hnear : ∀ x y,x∈D → B x y=false → near A x y := fun i j hi hj=>local_D_near hsF hdis hcover i j (mem_filter.mp hi).2 hj
  have H:=cheap_window_high_D_complete hd hp hp' hn hpar hsG hsF hlG hlF hdis hf hcover hx0 hu hcheap
  change (d,p,m,r)=(4,3,2,1) ∨ ∃ i : Fin K.card,F u (pick K i)=true ∧ m+r<GraphClassRows.d A i ∧
     ∀ j,F u (pick K j)=true → j≠i → A i j=true at H
  rcases H with H|⟨i,hi,_hdeg,hAdj⟩
  · exact Or.inl H
  · have hiD : i∈D := mem_filter.mpr ⟨mem_univ _,hi⟩
    have hAd : ∀ x∈D.erase i,A i x=true := fun x hx=>hAdj x (mem_filter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1
    have h := lemmaA_transfer hKC hiD hD (fun _ _=>hsG _ _) (fun _=>hlG _) (fun _=>hlF _) (fun _ _=>hdis _ _) hB hnear hconn hAd he
    rcases h with h|h
    · exact Or.inr (Or.inr ⟨i,hi,h,hAdj⟩)
    · exact Or.inr (Or.inl h)
#print axioms cheap_window_full_second_hub

theorem hub_split {k d p r : ℕ} {A B : Fin k→Fin k→Bool} {D : Finset (Fin k)} {b : Fin k}
    (hk : k=d+p+r) (hb : b∈D) (hD : D.card=d) (hl : ∀ x,A x x=false)
    (hlB : ∀ x,B x x=false) (hdis : ∀ x y,A x y=true → B x y=false)
    (hB : GraphClassRows.d B b=r) (hfull : GraphClassRows.d A b=d+p-1)
    (hAdj : ∀ x∈D.erase b,A b x=true) :
    let X:=D.erase b
    let R:=nonnbr A b
    let P:=nbr A b\X
    X.card=d-1 ∧ R.card=r ∧ P.card=p ∧ nbr B b=R ∧ Disjoint R X ∧ Disjoint R P ∧ Disjoint X P ∧
      univ.erase b=(R∪X)∪P := by
  classical
  dsimp only
  let X:=D.erase b
  let R:=nonnbr A b
  let P:=nbr A b\X
  have hXC : X.card=d-1 := by dsimp [X]; rw [card_erase_of_mem hb,hD]
  have hN : nbr A b⊆univ.erase b := by
    intro x hx
    have hxG := (mem_filter.mp hx).2
    have hxb : x≠b := by intro h; subst x; rw [hl b] at hxG; contradiction
    simp [hxb]
  have hR := Finset.card_sdiff_add_card_eq_card hN
  change R.card+(nbr A b).card=(univ.erase b).card at hR
  rw [nbr_card,hfull,card_erase_of_mem (mem_univ b),card_univ,Fintype.card_fin] at hR
  have hdpos : 1≤d := by rw [←hD]; exact card_pos.mpr ⟨b,hb⟩
  have hRC : R.card=r := by omega
  have hBR : nbr B b⊆R := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    have hxb : x≠b := by intro h; subst x; rw [hlB b] at hh; contradiction
    have hA : A b x=false := by
      cases he : A b x
      · rfl
      · rw [hdis b x he] at hh; contradiction
    exact mem_sdiff.mpr ⟨by simp [hxb],by simp [nbr,hA]⟩
  have hB_eq : nbr B b=R := Finset.eq_of_subset_of_card_le hBR (by rw [nbr_card,hB,hRC])
  have hX : X⊆nbr A b := fun x hx=>mem_filter.mpr ⟨mem_univ _,hAdj x hx⟩
  have hPC := Finset.card_sdiff_add_card_eq_card hX
  change P.card+X.card=(nbr A b).card at hPC
  rw [hXC,nbr_card,hfull] at hPC
  have hPC' : P.card=p := by omega
  have hRX : Disjoint R X := by rw [Finset.disjoint_left]; intro x hx hx'; exact (mem_sdiff.mp hx).2 (hX hx')
  have hRP : Disjoint R P := by rw [Finset.disjoint_left]; intro x hx hx'; exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hx').1
  have hXP : Disjoint X P := by rw [Finset.disjoint_left]; intro x hx hx'; exact (mem_sdiff.mp hx').2 hx
  have hpart : univ.erase b=(R∪X)∪P := by
    ext x
    simp only [mem_union]
    constructor
    · intro hx
      by_cases hA : x∈nbr A b
      · by_cases hX : x∈X
        · exact Or.inl (Or.inr hX)
        · exact Or.inr (mem_sdiff.mpr ⟨hA,hX⟩)
      · exact Or.inl (Or.inl (mem_sdiff.mpr ⟨hx,hA⟩))
    · rintro ((hx|hx)|hx)
      · exact (mem_sdiff.mp hx).1
      · exact hN (hX hx)
      · exact hN (mem_sdiff.mp hx).1
  exact ⟨hXC,hRC,hPC',hB_eq,hRX,hRP,hXP,hpart⟩
#print axioms hub_split

theorem hub_demand {k d p : ℕ} {B : Fin k→Fin k→Bool} {b : Fin k} {R X P : Finset (Fin k)}
    (hp : 1≤p) (hPC : P.card=p) (hsB : ∀ x y,B x y=B y x)
    (hlB : ∀ x,B x x=false) (hPdeg : ∀ y∈P,GraphClassRows.d B y=d)
    (hPb : ∀ y∈P,B y b=false)
    (hdis : Disjoint (R∪X) P) (hpart : univ.erase b=(R∪X)∪P) :
    p*(d+1-p)≤∑ v∈R∪X,(nbr B v∩P).card := by
  classical
  let S:=R∪X
  have hEach : ∀ y∈P,d+1≤(nbr B y∩S).card+p := by
    intro y hy
    have hSub : nbr B y⊆S∪P := by
      intro z hz
      have hB := (mem_filter.mp hz).2
      have hne : z≠b := by intro he; subst z; rw [hPb y hy] at hB; contradiction
      rw [←hpart]; simp [hne]
    have hEq : nbr B y=(nbr B y∩S)∪(nbr B y∩P) := by
      ext z
      simp only [mem_union,mem_inter]
      constructor
      · intro hz
        have h := mem_union.mp (hSub hz)
        tauto
      · tauto
    have hdis' : Disjoint (nbr B y∩S) (nbr B y∩P) := by
      rw [Finset.disjoint_left] at hdis ⊢
      intro x hx hx'
      exact hdis (mem_inter.mp hx).2 (mem_inter.mp hx').2
    have hh := congrArg Finset.card hEq
    rw [nbr_card,hPdeg y hy,card_union_of_disjoint hdis'] at hh
    have hcard : (nbr B y∩P).card≤p-1 := by
      have hs : nbr B y∩P⊆P.erase y := by
        intro z hz
        have ⟨hzB,hzP⟩:=mem_inter.mp hz
        have hne : z≠y := by intro h; subst z; simp [nbr,hlB] at hzB
        exact mem_erase.mpr ⟨hne,hzP⟩
      have hc := card_le_card hs
      rw [card_erase_of_mem hy,hPC] at hc
      exact hc
    omega
  have hlo : ∀ y∈P,d+1-p≤(nbr B y∩S).card := by intro y hy; have h:=hEach y hy; omega
  calc
    _=∑ y∈P,(d+1-p) := by simp [hPC]
    _≤∑ y∈P,(nbr B y∩S).card := sum_le_sum hlo
    _=∑ v∈R∪X,(nbr B v∩P).card := (crossF_count S P hsB).symm

theorem outside_R_forbidden {A B : Fin n→Fin n→Bool} {b x y : Fin n}
    (hs : ∀ x y,A x y=A y x) (hx : x≠b) (hy : y∈nonnbr A b)
    (hcover : B x y=false → near A x y) (hfar : y∉comp A b x) : B x y=true := by
  classical
  have hR := mem_sdiff.mp hy
  have hyb := (mem_erase.mp hR.1).1
  have hAby : A b y=false := by simpa [nbr] using hR.2
  have hAyb : A y b=false := by rw [hs y b]; exact hAby
  cases he : B x y
  · have hn := near_avoids hyb hx hAyb (near_symm hs (hcover he))
    exact (hfar (comp_mem.mpr ⟨hyb,reach_symm hs hn⟩)).elim
  · rfl

theorem supply_X {A B : Fin n→Fin n→Bool} {b x : Fin n} {P : Finset (Fin n)} {r p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hx : x≠b)
    (hB : GraphClassRows.d B x=r) (hR : (nonnbr A b).card=r) (hP : P.card=p)
    (hdis : Disjoint (nonnbr A b) P)
    (hcover : ∀ y,B x y=false → near A x y) :
    (nbr B x∩P).card≤min p (nonnbr A b∩comp A b x).card := by
  classical
  let R:=nonnbr A b
  let C:=comp A b x
  have hfar : R\C⊆nbr B x := by
    intro y hy
    have ⟨hyR,hyC⟩:=mem_sdiff.mp hy
    exact mem_filter.mpr ⟨mem_univ _,outside_R_forbidden hs hx hyR (hcover y) hyC⟩
  have hsub : (R\C)∪(nbr B x∩P)⊆nbr B x := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact hfar h
    · exact (mem_inter.mp h).1
  have hd : Disjoint (R\C) (nbr B x∩P) := by
    rw [Finset.disjoint_left] at hdis ⊢
    intro y hy hy'
    exact hdis (mem_sdiff.mp hy).1 (mem_inter.mp hy').2
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd,nbr_card,hB] at hc
  have hsum : (R\C).card+(R∩C).card=R.card := by
    rw [Finset.card_sdiff,inter_comm C R]
    have hh : (R∩C).card≤R.card := card_le_card inter_subset_left
    omega
  have hcap : (nbr B x∩P).card≤P.card := card_le_card inter_subset_right
  change (nbr B x∩P).card≤min p (R∩C).card
  change R.card=r at hR
  exact le_min (by omega) (by omega)

#print axioms hub_demand
#print axioms outside_R_forbidden
#print axioms supply_X

theorem supply_R {A B : Fin n→Fin n→Bool} {b y : Fin n} {X P : Finset (Fin n)} {d p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hyR : y∈nonnbr A b) (hBb : B y b=true) (hBy : GraphClassRows.d B y=d)
    (hd : 1≤d) (hX : X.card=d-1) (hP : P.card=p)
    (hbX : b∉X) (hbP : b∉P) (hdis : Disjoint X P)
    (hcover : ∀ x∈X,B x y=false → near A x y) :
    (nbr B y∩P).card≤min p (X∩comp A b y).card := by
  classical
  let C:=comp A b y
  let E:=insert b (X\C)
  have hfar : E⊆nbr B y := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · subst x; exact mem_filter.mpr ⟨mem_univ _,hBb⟩
    · have ⟨hxX,hxC⟩:=mem_sdiff.mp h
      have hxb : x≠b := by intro he; subst x; exact hbX hxX
      have hfar' : y∉comp A b x := by
        intro hy
        have h := reach_symm hs (comp_mem.mp hy).2
        exact hxC (comp_mem.mpr ⟨hxb,h⟩)
      have hB := outside_R_forbidden hs hxb hyR (hcover x hxX) hfar'
      exact mem_filter.mpr ⟨mem_univ _,by rw [hsB y x]; exact hB⟩
  have hsub : E∪(nbr B y∩P)⊆nbr B y := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact hfar h
    · exact (mem_inter.mp h).1
  have hdE : Disjoint E (nbr B y∩P) := by
    rw [Finset.disjoint_left] at hdis ⊢
    intro z hz hz'
    rcases mem_insert.mp hz with h|h
    · subst z; exact hbP (mem_inter.mp hz').2
    · exact hdis (mem_sdiff.mp h).1 (mem_inter.mp hz').2
  have hE : E.card=(X\C).card+1 := by
    dsimp [E]
    rw [card_insert_of_notMem (by simp [hbX])]
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdE,hE,nbr_card,hBy] at hc
  have hsum : (X\C).card+(X∩C).card=X.card := by
    rw [Finset.card_sdiff,inter_comm C X]
    have hh : (X∩C).card≤X.card := card_le_card inter_subset_left
    omega
  have hPcap : (nbr B y∩P).card≤P.card := card_le_card inter_subset_right
  change (nbr B y∩P).card≤min p (X∩C).card
  exact le_min (by omega) (by omega)
#print axioms supply_R

theorem comp_eq_of_reach {A : Fin n→Fin n→Bool} {b x y : Fin n}
    (hs : ∀ x y,A x y=A y x) (h : AvoidReach A b x y) :
    comp A b x=comp A b y := by
  ext z
  simp only [comp_mem]
  constructor
  · intro ⟨hzb,hxz⟩; exact ⟨hzb,(reach_symm hs h).trans hxz⟩
  · intro ⟨hzb,hyz⟩; exact ⟨hzb,h.trans hyz⟩

theorem root_partition {A : Fin n→Fin n→Bool} {b : Fin n} {S T : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hTS : T⊆S) (hb : b∉T) :
    let Q:=roots A b S
    let C:=fun q=>T∩comp A b q
    T=Q.biUnion C ∧ (↑Q : Set (Fin n)).PairwiseDisjoint C := by
  classical
  dsimp only
  let Q:=roots A b S
  let C:=fun q=>T∩comp A b q
  have hEq : T=Q.biUnion C := by
    ext x
    constructor
    · intro hx
      have hxb : x≠b := by intro h; subst x; exact hb hx
      obtain ⟨q,hq,hxq⟩ := root_exists hs (mem_erase.mpr ⟨hxb,hTS hx⟩)
      exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hx,comp_mem.mpr ⟨hxb,reach_symm hs hxq⟩⟩⟩
    · intro h
      obtain ⟨q,_,hx⟩:=mem_biUnion.mp h
      exact (mem_inter.mp hx).1
  have hDis : (↑Q : Set (Fin n)).PairwiseDisjoint C := by
    intro x hx y hy hne
    change Disjoint (C x) (C y)
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hxz := (comp_mem.mp (mem_inter.mp hz).2).2
    have hyz := (comp_mem.mp (mem_inter.mp hz').2).2
    exact hne (root_sep hs hx hy (hxz.trans (reach_symm hs hyz)))
  exact ⟨hEq,hDis⟩

theorem component_sum_bound {A : Fin n→Fin n→Bool} {b : Fin n} {S T : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hTS : T⊆S) (hb : b∉T)
    (f : Fin n→ℕ) (g : Finset (Fin n)→ℕ)
    (hcap : ∀ x∈T,f x≤g (comp A b x)) :
    (∑ x∈T,f x)≤∑ q∈roots A b S,(T∩comp A b q).card*g (comp A b q) := by
  classical
  obtain ⟨he,hdis⟩:=root_partition hs hTS hb
  conv_lhs => rw [he,sum_biUnion hdis]
  apply sum_le_sum
  intro q hq
  calc
    _≤∑ x∈T∩comp A b q,g (comp A b q) := by
      apply sum_le_sum
      intro x hx
      have hh := hcap x (mem_inter.mp hx).1
      rw [comp_eq_of_reach hs (comp_mem.mp (mem_inter.mp hx).2).2]
      exact hh
    _=_ := by simp

theorem aggregate_supply {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} {p J : ℕ}
    (hs : ∀ x y,A x y=A y x) (hbX : b∉X) (hbR : b∉R)
    (f : Fin n→ℕ) (hdemand : J≤(∑ x∈X,f x)+(∑ y∈R,f y))
    (hX : ∀ x∈X,f x≤min p (R∩comp A b x).card)
    (hR : ∀ y∈R,f y≤min p (X∩comp A b y).card) :
    J≤∑ q∈roots A b (X∪R), ((X∩comp A b q).card*min p (R∩comp A b q).card +
      (R∩comp A b q).card*min p (X∩comp A b q).card) := by
  classical
  have hx := component_sum_bound hs (subset_union_left : X⊆X∪R) hbX f (fun C=>min p (R∩C).card) hX
  have hr := component_sum_bound hs (subset_union_right : R⊆X∪R) hbR f (fun C=>min p (X∩C).card) hR
  rw [Finset.sum_add_distrib]
  exact le_trans hdemand (Nat.add_le_add hx hr)
#print axioms comp_eq_of_reach
#print axioms root_partition
#print axioms component_sum_bound
#print axioms aggregate_supply

noncomputable def mixedCost (x r : ℕ) : ℕ := if 0<x ∧ 0<r then x+r-1 else 0
theorem mixed_component_edge_count {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hXR : Disjoint X R) :
    (∑ q∈roots A b (X∪R),mixedCost (X∩comp A b q).card (R∩comp A b q).card)≤
      (insideEdges A (univ.erase b)).card := by
  classical
  let Q:=roots A b (X∪R)
  let C:=fun q=>comp A b q
  let E:=fun q=>insideEdges A (C q)
  have hdis : (↑Q : Set (Fin n)).PairwiseDisjoint E := by
    intro x hx y hy hne
    change Disjoint (E x) (E y)
    rw [Finset.disjoint_left]
    intro e he he'
    have hxz := (comp_mem.mp (mem_filter.mp he).2.1).2
    have hyz := (comp_mem.mp (mem_filter.mp he').2.1).2
    exact hne (root_sep hs hx hy (hxz.trans (reach_symm hs hyz)))
  have hsub : Q.biUnion E⊆insideEdges A (univ.erase b) := by
    intro e he
    obtain ⟨q,_,hq⟩:=mem_biUnion.mp he
    have hh := mem_filter.mp hq
    exact mem_filter.mpr ⟨hh.1,by simp [(comp_mem.mp hh.2.1).1,(comp_mem.mp hh.2.2).1]⟩
  have hEach : ∀ q∈Q,mixedCost (X∩C q).card (R∩C q).card≤(E q).card := by
    intro q hq
    by_cases h : 0<(X∩C q).card ∧ 0<(R∩C q).card
    · have hsub : (X∩C q)∪(R∩C q)⊆C q := by
        intro x hx
        rcases mem_union.mp hx with h|h
        · exact (mem_inter.mp h).2
        · exact (mem_inter.mp h).2
      have hdis' : Disjoint (X∩C q) (R∩C q) := by
        rw [Finset.disjoint_left] at hXR ⊢
        intro x hx hy; exact hXR (mem_inter.mp hx).1 (mem_inter.mp hy).1
      have hC := card_le_card hsub
      rw [card_union_of_disjoint hdis'] at hC
      have hCpos : 1≤(C q).card := by omega
      have he : (C q).card-1≤(E q).card := by
        dsimp [E,C] at *
        rw [←reindex_edges (G:=A)]
        exact connected_edges_lower hCpos (reindex_connected hs hl)
      unfold mixedCost
      rw [ite_eq_left h]
      omega
    · rw [mixedCost,ite_eq_right h]
      exact Nat.zero_le _
  have hsum : ∑ q∈Q,mixedCost (X∩C q).card (R∩C q).card≤∑ q∈Q,(E q).card := sum_le_sum hEach
  rw [←card_biUnion hdis] at hsum
  exact le_trans hsum (card_le_card hsub)

theorem hub_edge_cost_bound {k d p m r : ℕ} {A : Fin k→Fin k→Bool} {b : Fin k} {X R : Finset (Fin k)}
    (hk : k=d+p+r) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hXR : Disjoint X R) (he : (edgeSet A).card+2=k+m)
    (hfull : GraphClassRows.d A b=d+p-1) (_hm : 1≤m) (hp : 1≤p) :
    1+(∑ q∈roots A b (X∪R),mixedCost (X∩comp A b q).card (R∩comp A b q).card)≤m+r := by
  classical
  let E:=insideEdges A (univ.erase b)
  have hdis : Disjoint E (incidentEdges A b) := by
    rw [Finset.disjoint_left]
    intro e he hi
    have hh := (mem_filter.mp he).2
    rcases (mem_filter.mp hi).2 with h|h
    · exact (mem_erase.mp hh.1).1 h
    · exact (mem_erase.mp hh.2).1 h
  have hsub : E∪incidentEdges A b⊆edgeSet A := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hu:=card_le_card hsub
  rw [card_union_of_disjoint hdis,incident_card hs hl] at hu
  have hc:=mixed_component_edge_count (b:=b) hs hl hXR
  change _≤E.card at hc
  omega
#print axioms mixed_component_edge_count
#print axioms hub_edge_cost_bound

theorem hub_numeric_constraints {k d p m r : ℕ} {A B : Fin k→Fin k→Bool} {D : Finset (Fin k)} {b : Fin k}
    (hk : k=d+p+r) (hb : b∈D) (hD : D.card=d) (hd : 1≤d) (hp : 1≤p) (hm : 1≤m)
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hl : ∀ x,A x x=false) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hDegD : ∀ x∈D,GraphClassRows.d B x=r)
    (hDegL : ∀ x∉D,GraphClassRows.d B x=d)
    (hcover : ∀ x y,x∈D → B x y=false → near A x y)
    (he : (edgeSet A).card+2=k+m) (hfull : GraphClassRows.d A b=d+p-1)
    (hAdj : ∀ x∈D.erase b,A b x=true) :
    let X:=D.erase b
    let R:=nonnbr A b
    let Q:=roots A b (X∪R)
    let a:=fun q=>(X∩comp A b q).card
    let c:=fun q=>(R∩comp A b q).card
    p*(d+1-p)≤∑ q∈Q,(a q*min p (c q)+c q*min p (a q)) ∧
    1+(∑ q∈Q,mixedCost (a q) (c q))≤m+r ∧
    (∑ q∈Q,a q)=d-1 ∧ (∑ q∈Q,c q)=r := by
  classical
  dsimp only
  let X:=D.erase b
  let R:=nonnbr A b
  let P:=nbr A b\X
  obtain ⟨hXC,hRC,hPC,hBR,hRX,hRP,hXP,hpart⟩:=hub_split hk hb hD hl hlB hdis (hDegD b hb) hfull hAdj
  change X.card=d-1 at hXC
  change R.card=r at hRC
  change P.card=p at hPC
  change nbr B b=R at hBR
  change Disjoint R X at hRX
  change Disjoint R P at hRP
  change Disjoint X P at hXP
  change univ.erase b=(R∪X)∪P at hpart
  have hbX : b∉X := by simp [X]
  have hbR : b∉R := by simp [R,nonnbr]
  have hbP : b∉P := by simp [P,nbr,hl]
  have hRD : ∀ y∈R,y∉D := by
    intro y hy hyD
    have hne : y≠b := by intro h; subst y; exact hbR hy
    exact Finset.disjoint_left.mp hRX hy (mem_erase.mpr ⟨hne,hyD⟩)
  have hPD : ∀ y∈P,y∉D := by
    intro y hy hyD
    have hne : y≠b := by intro h; subst y; exact hbP hy
    exact Finset.disjoint_left.mp hXP (mem_erase.mpr ⟨hne,hyD⟩) hy
  have hPb : ∀ y∈P,B y b=false := by
    intro y hy; rw [hsB y b]
    exact hdis b y (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hRb : ∀ y∈R,B y b=true := by
    intro y hy; rw [hsB y b]
    rw [←hBR] at hy
    exact (mem_filter.mp hy).2
  have hdis' : Disjoint (R∪X) P := disjoint_union_left.mpr ⟨hRP,hXP⟩
  have hdem := hub_demand hp hPC hsB hlB (fun y hy=>hDegL y (hPD y hy)) hPb hdis' hpart
  rw [sum_union hRX] at hdem
  have hdem' : p*(d+1-p)≤(∑ x∈X,(nbr B x∩P).card)+(∑ y∈R,(nbr B y∩P).card) := by omega
  have hX : ∀ x∈X,(nbr B x∩P).card≤min p (R∩comp A b x).card := by
    intro x hx
    exact supply_X hs (mem_erase.mp hx).1 (hDegD x (mem_erase.mp hx).2) hRC hPC hRP (fun y=>hcover x y (mem_erase.mp hx).2)
  have hR : ∀ y∈R,(nbr B y∩P).card≤min p (X∩comp A b y).card := by
    intro y hy
    exact supply_R hs hsB hy (hRb y hy) (hDegL y (hRD y hy)) hd hXC hPC hbX hbP hXP
      (fun x hx=>hcover x y (mem_erase.mp hx).2)
  have hSupply := aggregate_supply hs hbX hbR (fun x=>(nbr B x∩P).card) hdem' hX hR
  have hCost := hub_edge_cost_bound hk hs hl hRX.symm he hfull hm hp
  obtain ⟨hXe,hXd⟩:=root_partition hs (subset_union_left : X⊆X∪R) hbX
  obtain ⟨hRe,hRd⟩:=root_partition hs (subset_union_right : R⊆X∪R) hbR
  have hSumX := congrArg Finset.card hXe
  rw [card_biUnion hXd,hXC] at hSumX
  have hSumR := congrArg Finset.card hRe
  rw [card_biUnion hRd,hRC] at hSumR
  exact ⟨hSupply,hCost,hSumX.symm,hSumR.symm⟩
#print axioms hub_numeric_constraints


theorem actual_second_hub_constraints {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (b : Fin (comp G u x0).card) (hb : F u (pick (comp G u x0) b)=true)
    (hfull : GraphClassRows.d (reindex G (comp G u x0)) b=d+p-1)
    (hAdj : ∀ j,F u (pick (comp G u x0) j)=true → j≠b → reindex G (comp G u x0) b j=true) :
    let K:=comp G u x0
    let r:=d-1-(outside G u x0).card
    let m:=(insideEdges G K).card+2-K.card
    let A:=reindex G K
    let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
    let X:=D.erase b
    let R:=nonnbr A b
    let Q:=roots A b (X∪R)
    let a:=fun q=>(X∩comp A b q).card
    let c:=fun q=>(R∩comp A b q).card
    p*(d+1-p)≤∑ q∈Q,(a q*min p (c q)+c q*min p (a q)) ∧
    1+(∑ q∈Q,mixedCost (a q) (c q))≤m+r ∧
    (∑ q∈Q,a q)=d-1 ∧ (∑ q∈Q,c q)=r := by
  classical
  dsimp only
  let K:=comp G u x0
  let r:=d-1-(outside G u x0).card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let B:=reindex F K
  let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
  have hN : 2*d<n := by omega
  obtain ⟨_,hdC,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hDK : nbr F u⊆K := D_in_comp hsG hsF hlF hdis hf hcover hN hx0
  have hD : D.card=d := by
    change (univ.filter (fun i : Fin K.card=>F u (pick K i)=true)).card=d
    rw [card_filter]
    exact (reindex_D_count K u hDK).trans hdC
  have hconn := reindex_connected (u:=u) (x0:=x0) hsG hlG
  have heA : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow : K.card-1≤(edgeSet A).card := connected_edges_lower (by omega) hconn
  have he : (edgeSet A).card+2=K.card+m := by dsimp [m]; omega
  have hm : 1≤m := by omega
  have hBD : ∀ x∈D,GraphClassRows.d B x=r := fun i hi=>local_F_degree hsG hsF hlF hdis hf hcover hN hx0 i (mem_filter.mp hi).2
  have hBL : ∀ x∉D,GraphClassRows.d B x=d := by
    intro i hi
    have hyD : F u (pick K i)=false := by
      cases h : F u (pick K i)
      · rfl
      · exact (hi (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    have hsub := L_F_in_comp hsG hsF hlF hdis hf hcover hN hx0 (pick_mem K i) hyD
    change GraphClassRows.d (reindex F K) i=d
    rw [reindex_degree,inter_eq_left.mpr hsub,nbr_card,hf]
  have hnear : ∀ x y,x∈D → B x y=false → near A x y := fun i j hi hj=>local_D_near hsF hdis hcover i j (mem_filter.mp hi).2 hj
  have hbD : b∈D := mem_filter.mpr ⟨mem_univ _,hb⟩
  have hAdj' : ∀ x∈D.erase b,A b x=true := fun x hx=>hAdj x (mem_filter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1
  exact hub_numeric_constraints hKC hbD hD (by omega) (by omega) hm
    (fun _ _=>hsG _ _) (fun _ _=>hsF _ _) (fun _=>hlG _) (fun _=>hlF _)
    (fun _ _=>hdis _ _) hBD hBL hnear he hfull hAdj'
#print axioms actual_second_hub_constraints


def hubSupply (p a c : ℕ) : ℕ := a*min p c+c*min p a

theorem hubSupply_prod (p a c : ℕ) : hubSupply p a c≤2*a*c := by
  unfold hubSupply
  have h1 := Nat.mul_le_mul_left a (min_le_right p c)
  have h2 := Nat.mul_le_mul_left c (min_le_right p a)
  nlinarith

theorem hubSupply_cap (p a c : ℕ) : hubSupply p a c≤p*(a+c) := by
  unfold hubSupply
  have h1 := Nat.mul_le_mul_left a (min_le_left p c)
  have h2 := Nat.mul_le_mul_left c (min_le_left p a)
  nlinarith

theorem hubSupply_sq (p a c : ℕ) : 2*hubSupply p a c≤(mixedCost a c+1)^2 := by
  classical
  by_cases ha : a=0
  · simp [ha,hubSupply,mixedCost]
  by_cases hc : c=0
  · simp [hc,hubSupply,mixedCost]
  have ht : mixedCost a c+1=a+c := by simp [mixedCost, Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hc]; omega
  rw [ht]
  have h:=hubSupply_prod p a c
  nlinarith [sq_nonneg ((a:ℤ)-(c:ℤ))]

theorem hubSupply_lin (p a c : ℕ) (hp : 1≤p) :
    (2*p-1)*hubSupply p a c≤2*p^2*mixedCost a c := by
  classical
  by_cases ha : a=0
  · simp [ha,hubSupply,mixedCost]
  by_cases hc : c=0
  · simp [hc,hubSupply,mixedCost]
  let t:=mixedCost a c
  let s:=a+c
  let v:=2*p-1
  have ht : t+1=s := by dsimp [t,s]; simp [mixedCost,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hc]; omega
  have hv : v+1=2*p := by dsimp [v]; omega
  have hs : 2≤s := by dsimp [s]; omega
  change v*hubSupply p a c≤2*p^2*t
  by_cases hlarge : 2*p≤s
  · have hcap : hubSupply p a c≤p*s := hubSupply_cap p a c
    have h1:=Nat.mul_le_mul_left v hcap
    have h2 : v*s≤2*p*t := by nlinarith
    have h3:=Nat.mul_le_mul_left p h2
    exact le_trans h1 (by nlinarith)
  · have hsl : s≤2*p := by omega
    have hprod:=hubSupply_prod p a c
    have hsq : 2*hubSupply p a c≤s^2 := by
      dsimp [s]; nlinarith [sq_nonneg ((a:ℤ)-(c:ℤ))]
    have hvs : 2*p≤v*s := by
      have h:=Nat.mul_le_mul_left v hs
      nlinarith
    have hfactor : (2*(p:ℤ)-s)*((v:ℤ)*s-2*p)≥0 := by
      apply mul_nonneg
      · exact sub_nonneg.mpr (by exact_mod_cast hsl)
      · exact sub_nonneg.mpr (by exact_mod_cast hvs)
    have h4 : v*s^2≤4*p^2*t := by
      zify at hv ht ⊢
      linear_combination hfactor + (2*(p:ℤ)*(s:ℤ))*hv - (4*(p:ℤ)^2)*ht
    have h5:=Nat.mul_le_mul_left v hsq
    nlinarith

#print axioms hubSupply_sq
#print axioms hubSupply_lin


theorem hubSupply_zero (p a c : ℕ) (h : mixedCost a c=0) : hubSupply p a c=0 := by
  classical
  by_cases ha : a=0
  · simp [hubSupply,ha]
  by_cases hc : c=0
  · simp [hubSupply,hc]
  simp [mixedCost,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hc] at h
  omega

theorem hubSupply_sum_sq {ι : Type*} (Q : Finset ι) (p : ℕ) (a c : ι→ℕ) :
    2*(∑ q∈Q,hubSupply p (a q) (c q))≤(1+∑ q∈Q,mixedCost (a q) (c q))^2 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert x Q hx ih =>
    rw [sum_insert hx,sum_insert hx]
    let t:=mixedCost (a x) (c x)
    let u:=∑ q∈Q,mixedCost (a q) (c q)
    let S:=∑ q∈Q,hubSupply p (a q) (c q)
    change 2*(hubSupply p (a x) (c x)+S)≤(1+(t+u))^2
    change 2*S≤(1+u)^2 at ih
    have hh : 2*hubSupply p (a x) (c x)≤(t+1)^2 := hubSupply_sq p (a x) (c x)
    by_cases ht : t=0
    · have hz := hubSupply_zero p (a x) (c x) ht
      simpa [ht,hz] using ih
    by_cases hu : u=0
    · have hS : S=0 := by rw [hu] at ih; omega
      rw [hS,hu]; nlinarith
    have htu : 1≤t*u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ht hu)
    nlinarith

theorem hubSupply_sum_lin {ι : Type*} (Q : Finset ι) (p : ℕ) (a c : ι→ℕ) (hp : 1≤p) :
    (2*p-1)*(∑ q∈Q,hubSupply p (a q) (c q))≤2*p^2*(∑ q∈Q,mixedCost (a q) (c q)) := by
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun q _=>hubSupply_lin p (a q) (c q) hp)

#print axioms hubSupply_sum_sq
#print axioms hubSupply_sum_lin


theorem hubSupply_counting {ι : Type*} (Q : Finset ι) (p j N : ℕ) (a c : ι→ℕ)
    (hp : 1≤p) (hd : p*j≤∑ q∈Q,hubSupply p (a q) (c q))
    (he : 1+(∑ q∈Q,mixedCost (a q) (c q))≤N) :
    2*p*j≤N*N ∧ j+1-j/(2*p)≤N := by
  let S:=∑ q∈Q,hubSupply p (a q) (c q)
  let T:=∑ q∈Q,mixedCost (a q) (c q)
  change p*j≤S at hd
  change 1+T≤N at he
  have hsq : 2*S≤(1+T)^2 := hubSupply_sum_sq Q p a c
  have hs := Nat.mul_self_le_mul_self he
  have hlin : (2*p-1)*S≤2*p^2*T := hubSupply_sum_lin Q p a c hp
  have h1:=Nat.mul_le_mul_left (2*p-1) hd
  have h2 : (p*j)*(2*p-1)≤p*(2*p*T) := by
    have hh:=le_trans h1 hlin
    simpa only [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
  have h3 : j*(2*p-1)≤2*p*T := by
    exact Nat.le_of_mul_le_mul_left (c:=p) (by simpa only [Nat.mul_assoc] using h2) (by omega)
  have hpos : 0<2*p := by omega
  let q:=j/(2*p)
  have hq : j<(q+1)*(2*p) := by
    dsimp [q]; have h:=Nat.mod_add_div j (2*p)
    have hm:=Nat.mod_lt j hpos
    nlinarith only [h,hm]
  have hv : 2*p-1+1=2*p := by omega
  rw [pow_two] at hsq
  refine ⟨?_,?_⟩
  · rw [Nat.mul_assoc]; exact le_trans (Nat.mul_le_mul_left 2 hd) (le_trans hsq hs)
  change j+1-q≤N
  by_contra! hh
  have h4 : T+q+1≤j := by omega
  have h5:=Nat.mul_le_mul_left (2*p) h4
  have h6:=congrArg (fun x : ℕ=>j*x) hv
  nlinarith only [h3,h5,hq,h6]
#print axioms hubSupply_counting


theorem actual_second_hub_counting {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (b : Fin (comp G u x0).card) (hb : F u (pick (comp G u x0) b)=true)
    (hfull : GraphClassRows.d (reindex G (comp G u x0)) b=d+p-1)
    (hAdj : ∀ j,F u (pick (comp G u x0) j)=true → j≠b → reindex G (comp G u x0) b j=true) :
    let K:=comp G u x0
    let r:=d-1-(outside G u x0).card
    let m:=(insideEdges G K).card+2-K.card
    let j:=d+1-p
    max (HubEndpointCheck.cr (2*p*j)) (j+1-j/(2*p))≤m+r := by
  classical
  dsimp only
  let K:=comp G u x0
  let r:=d-1-(outside G u x0).card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
  let X:=D.erase b
  let R:=nonnbr A b
  let Q:=roots A b (X∪R)
  let a:=fun q=>(X∩comp A b q).card
  let c:=fun q=>(R∩comp A b q).card
  obtain ⟨hSupply,hCost,_,_⟩:=actual_second_hub_constraints hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0 b hb hfull hAdj
  change p*(d+1-p)≤∑ q∈Q,hubSupply p (a q) (c q) at hSupply
  change 1+(∑ q∈Q,mixedCost (a q) (c q))≤m+r at hCost
  obtain ⟨hsq,hlin⟩:=hubSupply_counting Q p (d+1-p) (m+r) a c (by omega) hSupply hCost
  exact max_le ((HubEndpointCheck.cr_le_iff _ _).2 hsq) hlin

theorem cheap_window_no_off_strip {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hpar : (d*p)%2=0) (hne : (d,p)≠(4,2)) (hne' : (d,p)≠(4,3))
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (hu : GraphClassRows.d G u=d+p-1)
    (hstrip : HubEndpointCheck.strip p (d+1-p)=0)
    (hcheap : (edgeSet G).card+2*d+3≤2*n+HubEndpointCheck.sFor d p) : False := by
  classical
  let K:=comp G u x0
  let O:=outside G u x0
  let r:=d-1-O.card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  obtain ⟨_,_,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hconn : ∀ i j,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) i j := reindex_connected hsG hlG
  have hE : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow := connected_edges_lower (show 1≤K.card by omega) hconn
  have hpart := edge_partition (u:=u) (x0:=x0) hsG hlG
  change (edgeSet G).card=GraphClassRows.d G u+(insideEdges G K).card+(insideEdges G O).card at hpart
  have hS : m+r≤HubEndpointCheck.sFor d p := by dsimp [m]; omega
  have hstrict := HubEndpointCheck.sFor_le_dminus2 hd hp hp' hpar hne hne'
  have H:=cheap_window_full_second_hub hd hp hp' hn hpar hsG hsF hlG hlF hdis hf hcover hx0 hu hcheap
  change (d,p,m,r)=(4,3,2,1) ∨ d-1≤m+r ∨
    ∃ b : Fin K.card,F u (pick K b)=true ∧ GraphClassRows.d A b=d+p-1 ∧
      ∀ j,F u (pick K j)=true → j≠b → A b j=true at H
  rcases H with H|H|⟨b,hb,hfull,hAdj⟩
  · exact hne' (congrArg (fun t : ℕ×ℕ×ℕ×ℕ=>(t.1,t.2.1)) H)
  · omega
  · have hM := actual_second_hub_counting hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0 b hb hfull hAdj
    change max (HubEndpointCheck.cr (2*p*(d+1-p))) (d+1-p+1-(d+1-p)/(2*p))≤m+r at hM
    change m+r≤max (HubEndpointCheck.cr (2*p*(d+1-p))) (d+1-p+1-(d+1-p)/(2*p))+HubEndpointCheck.strip p (d+1-p)-1 at hS
    rw [hstrip,Nat.add_zero] at hS
    have hpos : 1≤m+r := by dsimp [m]; omega
    omega
#print axioms actual_second_hub_counting
#print axioms cheap_window_no_off_strip


theorem degree_split_hub {k : ℕ} {B : Fin k→Fin k→Bool} {b v : Fin k} {X R P : Finset (Fin k)}
    (hRX : Disjoint R X) (hRP : Disjoint R P) (hXP : Disjoint X P)
    (hpart : univ.erase b=(R∪X)∪P) :
    GraphClassRows.d B v=(nbr B v∩R).card+(nbr B v∩X).card+(nbr B v∩P).card+
      if B v b=true then 1 else 0 := by
  classical
  have he : nbr B v=(nbr B v∩(R∪X))∪(nbr B v∩P)∪(nbr B v∩{b}) := by
    ext y
    simp only [mem_union,mem_inter,mem_singleton]
    have hh : y∈univ.erase b ↔ y∈(R∪X)∪P := by rw [hpart]
    simp only [mem_erase,mem_univ,and_true,mem_union] at hh
    by_cases hy : y=b <;> tauto
  have hdis : Disjoint (nbr B v∩(R∪X)) (nbr B v∩P) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    rcases mem_union.mp (mem_inter.mp hy).2 with hyR|hyX
    · exact Finset.disjoint_left.mp hRP hyR (mem_inter.mp hy').2
    · exact Finset.disjoint_left.mp hXP hyX (mem_inter.mp hy').2
  have hdis' : Disjoint ((nbr B v∩(R∪X))∪(nbr B v∩P)) (nbr B v∩{b}) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have hyb := mem_singleton.mp (mem_inter.mp hy').2
    subst y
    have h := mem_union.mp hy
    have hb : b∈(R∪X)∪P := by
      rcases h with h|h
      · exact mem_union.mpr (Or.inl (mem_inter.mp h).2)
      · exact mem_union.mpr (Or.inr (mem_inter.mp h).2)
    rw [←hpart] at hb
    exact (mem_erase.mp hb).1 rfl
  have hdis'' : Disjoint (nbr B v∩R) (nbr B v∩X) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact Finset.disjoint_left.mp hRX (mem_inter.mp hy).2 (mem_inter.mp hy').2
  have h := congrArg Finset.card he
  rw [nbr_card,card_union_of_disjoint hdis',card_union_of_disjoint hdis,inter_union_distrib_left,card_union_of_disjoint hdis''] at h
  by_cases hb : B v b=true
  · have he' : nbr B v∩{b}={b} := by ext y; simp only [mem_inter,mem_singleton]; constructor; exact And.right; intro hy; subst y; exact ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
    rw [he',card_singleton] at h
    simpa [hb] using h
  · have he' : nbr B v∩{b}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyb := mem_singleton.mp (mem_inter.mp hy).2
      subst y
      exact hb (mem_filter.mp (mem_inter.mp hy).1).2
    rw [he',card_empty] at h
    simpa [hb] using h

theorem hub_strip_local_balance {k d p r : ℕ} {B : Fin k→Fin k→Bool} {b v : Fin k}
    {X R P : Finset (Fin k)}
    (hRX : Disjoint R X) (hRP : Disjoint R P) (hXP : Disjoint X P)
    (hpart : univ.erase b=(R∪X)∪P) (hXC : X.card=d-1) (hRC : R.card=r)
    (hPC : P.card=p) (hd : 1≤d) :
    (v∈X → GraphClassRows.d B v=r → B v b=false →
      (nbr B v∩P).card+(nbr B v∩X).card=(R\nbr B v).card ∧ (nbr B v∩P).card≤p) ∧
    (v∈R → GraphClassRows.d B v=d → B v b=true →
      (nbr B v∩P).card+(nbr B v∩R).card=(X\nbr B v).card ∧ (nbr B v∩P).card≤p) := by
  classical
  have hs := degree_split_hub (B:=B) (v:=v) hRX hRP hXP hpart
  have hcap := card_le_card (inter_subset_right : nbr B v∩P⊆P)
  rw [hPC] at hcap
  constructor
  · intro _ hv hb
    rw [hv,hb] at hs
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at hs
    have h : (R\nbr B v).card+(nbr B v∩R).card=R.card := by
      rw [Finset.card_sdiff]
      exact Nat.sub_add_cancel (card_le_card (inter_subset_right : nbr B v∩R⊆R))
    rw [hRC] at h
    exact ⟨by omega,hcap⟩
  · intro _ hv hb
    rw [hv,hb] at hs
    simp only [ite_true] at hs
    have h : (X\nbr B v).card+(nbr B v∩X).card=X.card := by
      rw [Finset.card_sdiff]
      exact Nat.sub_add_cancel (card_le_card (inter_subset_right : nbr B v∩X⊆X))
    rw [hXC] at h
    exact ⟨by omega,hcap⟩
#print axioms degree_split_hub
#print axioms hub_strip_local_balance


theorem cross_near_without_hub {A B : Fin n→Fin n→Bool} {b x y : Fin n}
    (hR : y∈nonnbr A b)
    (hcover : B x y=false → near A x y) (hB : B x y=false) :
    x=y ∨ A x y=true ∨ ∃ z,z≠b ∧ A x z=true ∧ A z y=true := by
  have hAby : A b y=false := by
    simpa [nbr] using (mem_sdiff.mp hR).2
  rcases hcover hB with h|h|⟨z,hxz,hzy⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨z,?_,hxz,hzy⟩)
    intro he
    subst z
    rw [hAby] at hzy
    contradiction
#print axioms cross_near_without_hub


theorem hub_double_demand {k d p : ℕ} {B : Fin k→Fin k→Bool} {b v : Fin k} {X R P : Finset (Fin k)}
    (hlB : ∀ x,B x x=false)
    (hRX : Disjoint R X) (hRP : Disjoint R P) (hXP : Disjoint X P)
    (hpart : univ.erase b=(R∪X)∪P) (hPC : P.card=p) (hv : v∈P)
    (hdeg : GraphClassRows.d B v=d) (hb : B v b=false) :
    d+1-p≤(nbr B v∩(R∪X)).card := by
  classical
  have h := degree_split_hub (B:=B) (v:=v) hRX hRP hXP hpart
  rw [hdeg,hb] at h
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at h
  have hp : 1≤p := by rw [←hPC]; exact card_pos.mpr ⟨v,hv⟩
  have hcap : (nbr B v∩P).card≤p-1 := by
    have hsub : nbr B v∩P⊆P.erase v := by
      intro z hz
      have hne : z≠v := by intro h'; subst z; simp [nbr,hlB] at hz
      exact mem_erase.mpr ⟨hne,(mem_inter.mp hz).2⟩
    have h' := card_le_card hsub
    rw [card_erase_of_mem hv,hPC] at h'
    exact h'
  have hdis : Disjoint (nbr B v∩R) (nbr B v∩X) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact Finset.disjoint_left.mp hRX (mem_inter.mp hy).2 (mem_inter.mp hy').2
  rw [inter_union_distrib_left,card_union_of_disjoint hdis]
  omega

theorem hub_strip_frame {k d p r : ℕ} {A B : Fin k→Fin k→Bool} {D : Finset (Fin k)} {b : Fin k}
    (hk : k=d+p+r) (hb : b∈D) (hD : D.card=d) (hd : 1≤d) (hp : 1≤p)
    (hsB : ∀ x y,B x y=B y x)
    (hl : ∀ x,A x x=false) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hDegD : ∀ x∈D,GraphClassRows.d B x=r)
    (hDegL : ∀ x∉D,GraphClassRows.d B x=d)
    (hcover : ∀ x y,x∈D → B x y=false → near A x y)
    (hfull : GraphClassRows.d A b=d+p-1)
    (hAdj : ∀ x∈D.erase b,A b x=true) :
    let X:=D.erase b
    let R:=nonnbr A b
    let P:=nbr A b\X
    let t:=fun v=>(nbr B v∩P).card
    (∀ x∈X,t x+(nbr B x∩X).card=(R\nbr B x).card ∧ t x≤p) ∧
    (∀ y∈R,t y+(nbr B y∩R).card=(X\nbr B y).card ∧ t y≤p) ∧
    p*(d+1-p)≤∑ v∈R∪X,t v ∧
    (∀ v∈P,d+1-p≤(nbr B v∩(R∪X)).card) ∧
    (∀ x∈X,∀ y∈R,B x y=false →
      x=y ∨ A x y=true ∨ ∃ z,z≠b ∧ A x z=true ∧ A z y=true) := by
  classical
  dsimp only
  let X:=D.erase b
  let R:=nonnbr A b
  let P:=nbr A b\X
  obtain ⟨hXC,hRC,hPC,hBR,hRX,hRP,hXP,hpart⟩:=hub_split hk hb hD hl hlB hdis (hDegD b hb) hfull hAdj
  change X.card=d-1 at hXC
  change R.card=r at hRC
  change P.card=p at hPC
  change nbr B b=R at hBR
  change Disjoint R X at hRX
  change Disjoint R P at hRP
  change Disjoint X P at hXP
  change univ.erase b=(R∪X)∪P at hpart
  have hbX : b∉X := by simp [X]
  have hbR : b∉R := by simp [R,nonnbr]
  have hbP : b∉P := by simp [P,nbr,hl]
  have hRD : ∀ y∈R,y∉D := by
    intro y hy hyD
    have hne : y≠b := by intro h; subst y; exact hbR hy
    exact Finset.disjoint_left.mp hRX hy (mem_erase.mpr ⟨hne,hyD⟩)
  have hPD : ∀ y∈P,y∉D := by
    intro y hy hyD
    have hne : y≠b := by intro h; subst y; exact hbP hy
    exact Finset.disjoint_left.mp hXP (mem_erase.mpr ⟨hne,hyD⟩) hy
  have hXb : ∀ x∈X,B x b=false := fun x hx=>by rw [hsB x b]; exact hdis b x (hAdj x hx)
  have hPb : ∀ y∈P,B y b=false := by
    intro y hy; rw [hsB y b]
    exact hdis b y (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hRb : ∀ y∈R,B y b=true := by
    intro y hy; rw [hsB y b]
    rw [←hBR] at hy
    exact (mem_filter.mp hy).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (hub_strip_local_balance (B:=B) (v:=x) hRX hRP hXP hpart hXC hRC hPC hd).1 hx
      (hDegD x (mem_erase.mp hx).2) (hXb x hx)
  · intro y hy
    exact (hub_strip_local_balance (B:=B) (v:=y) hRX hRP hXP hpart hXC hRC hPC hd).2 hy
      (hDegL y (hRD y hy)) (hRb y hy)
  · exact hub_demand hp hPC hsB hlB (fun y hy=>hDegL y (hPD y hy)) hPb
      (disjoint_union_left.mpr ⟨hRP,hXP⟩) hpart
  · intro v hv
    exact hub_double_demand hlB hRX hRP hXP hpart hPC hv (hDegL v (hPD v hv)) (hPb v hv)
  · intro x hx y hy
    exact cross_near_without_hub hy (hcover x y (mem_erase.mp hx).2)
#print axioms hub_double_demand
#print axioms hub_strip_frame

theorem actual_second_hub_strip_frame {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (b : Fin (comp G u x0).card) (hb : F u (pick (comp G u x0) b)=true)
    (hfull : GraphClassRows.d (reindex G (comp G u x0)) b=d+p-1)
    (hAdj : ∀ j,F u (pick (comp G u x0) j)=true → j≠b → reindex G (comp G u x0) b j=true) :
    let K:=comp G u x0
    let A:=reindex G K
    let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true

    let B:=reindex F K
    let X:=D.erase b
    let R:=nonnbr A b
    let P:=nbr A b\X
    let t:=fun v=>(nbr B v∩P).card
    (∀ x∈X,t x+(nbr B x∩X).card=(R\nbr B x).card ∧ t x≤p) ∧
    (∀ y∈R,t y+(nbr B y∩R).card=(X\nbr B y).card ∧ t y≤p) ∧
    p*(d+1-p)≤∑ v∈R∪X,t v ∧
    (∀ v∈P,d+1-p≤(nbr B v∩(R∪X)).card) ∧
    (∀ x∈X,∀ y∈R,B x y=false →
      x=y ∨ A x y=true ∨ ∃ z,z≠b ∧ A x z=true ∧ A z y=true) := by
  classical
  dsimp only
  let K:=comp G u x0
  let r:=d-1-(outside G u x0).card
  let A:=reindex G K
  let B:=reindex F K
  let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
  have hN : 2*d<n := by omega
  obtain ⟨_,hdC,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hDK : nbr F u⊆K := D_in_comp hsG hsF hlF hdis hf hcover hN hx0
  have hD : D.card=d := by
    change (univ.filter (fun i : Fin K.card=>F u (pick K i)=true)).card=d
    rw [card_filter]
    exact (reindex_D_count K u hDK).trans hdC
  have hBD : ∀ x∈D,GraphClassRows.d B x=r := fun i hi=>local_F_degree hsG hsF hlF hdis hf hcover hN hx0 i (mem_filter.mp hi).2
  have hBL : ∀ x∉D,GraphClassRows.d B x=d := by
    intro i hi
    have hyD : F u (pick K i)=false := by
      cases h : F u (pick K i)
      · rfl
      · exact (hi (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    have hsub := L_F_in_comp hsG hsF hlF hdis hf hcover hN hx0 (pick_mem K i) hyD
    change GraphClassRows.d (reindex F K) i=d
    rw [reindex_degree,inter_eq_left.mpr hsub,nbr_card,hf]
  have hnear : ∀ x y,x∈D → B x y=false → near A x y := fun i j hi hj=>local_D_near hsF hdis hcover i j (mem_filter.mp hi).2 hj
  have hbD : b∈D := mem_filter.mpr ⟨mem_univ _,hb⟩
  have hAdj' : ∀ x∈D.erase b,A b x=true := fun x hx=>hAdj x (mem_filter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1
  exact hub_strip_frame hKC hbD hD (by omega) (by omega)
    (fun _ _=>hsF _ _) (fun _=>hlG _) (fun _=>hlF _)
    (fun _ _=>hdis _ _) hBD hBL hnear hfull hAdj'
#print axioms actual_second_hub_strip_frame


theorem hub_small_gap (p a c : ℕ) (hp : 3≤p) (ha : 1≤a) (hc : 1≤c)
    (hs : a+c≤p) :
    hubSupply p a c+(p-2)≤p*mixedCost a c := by
  classical
  let s:=a+c
  let t:=mixedCost a c
  have ht : t+1=s := by dsimp [t,s]; simp [mixedCost,show 0<a by omega,show 0<c by omega]; omega
  have hsq : 2*hubSupply p a c≤s^2 := by
    dsimp [s]; have h:=hubSupply_prod p a c
    nlinarith [sq_nonneg ((a:ℤ)-(c:ℤ))]
  have h1 : (2:ℤ)≤s := by exact_mod_cast (show 2≤s by dsimp [s]; omega)
  have h2 : (s:ℤ)≤p := by exact_mod_cast hs
  have h3 : (3:ℤ)≤p := by exact_mod_cast hp
  have hmul := mul_nonneg (show 0≤(s:ℤ)-2 by linarith) (show 0≤2*(p:ℤ)-s-2 by linarith)
  change hubSupply p a c+(p-2)≤p*t
  zify [show 2≤p by omega] at ht hsq ⊢
  nlinarith only [ht,hsq,hmul,h1,h2,h3,congrArg (fun x : ℤ=>(2*(p:ℤ))*x) ht]

theorem hub_gap_scaled (p a c : ℕ) (hp : 3≤p) :
    (2*p-1)*hubSupply p a c+
      (if 0<a ∧ 0<c ∧ a+c≤p then (2*p-1)*(p-2) else 0)≤2*p^2*mixedCost a c := by
  classical
  by_cases h : 0<a ∧ 0<c ∧ a+c≤p
  · rw [ite_eq_left h]
    have hg:=hub_small_gap p a c hp h.1 h.2.1 h.2.2
    have hm:=Nat.mul_le_mul_left (2*p-1) hg
    rw [Nat.mul_add] at hm
    have hv : 2*p-1≤2*p := Nat.sub_le _ _
    have hh:=Nat.mul_le_mul_right (p*mixedCost a c) hv
    exact le_trans hm (by nlinarith only [hh])
  · rw [ite_eq_right h,Nat.add_zero]
    exact hubSupply_lin p a c (by omega)
#print axioms hub_small_gap
#print axioms hub_gap_scaled


theorem strip_active_count_numeric {p j T E Csmall Clarge : ℕ}
    (hp : 3≤p) (hj : 3*p≤j) (hj' : j≤4*p-3)
    (hT : T≤p/6+1) (hE : E+2≤j+T)
    (hcount : Csmall+p*Clarge≤E)
    (hgap : (2*p-1)*(p*j+(p-2)*Csmall)≤2*p^2*E) :
    E+Csmall+Clarge≤j+p := by
  by_cases H : p≤10
  · interval_cases p <;> omega
  · have hp11 : 11≤p := by omega
    have he3 : E≤3*(2*p-1) := by omega
    have he5 : E<5*p := by omega
    have hL : Clarge≤4 := by
      by_contra! h
      have hm:=Nat.mul_le_mul_left p (show 5≤Clarge by omega)
      omega
    let v:=2*p-1
    have hv : v+1=2*p := by dsimp [v]; omega
    change v*(p*j+(p-2)*Csmall)≤2*p^2*E at hgap
    have hE1 := Nat.mul_le_mul_left (v*p) hE
    have hE2 : p*E≤p*(3*v) := Nat.mul_le_mul_left p he3
    have hve := congrArg (fun z : ℕ=>p*E*z) hv
    have hgap' : v*((p-2)*Csmall)≤v*(p*(T+1)) := by nlinarith only [hgap,hE1,hE2,hve]
    have hS : (p-2)*Csmall≤p*(T+1) := Nat.le_of_mul_le_mul_left hgap' (by dsimp [v]; omega)
    have hcomp : 2*p≤3*(p-2) := by omega
    have hS2 := Nat.mul_le_mul_right Csmall hcomp
    have hS3 := Nat.mul_le_mul_left 3 hS
    have hS4 : p*(2*Csmall)≤p*(3*(T+1)) := by nlinarith only [hS2,hS3]
    have hs : 2*Csmall≤3*(T+1) := Nat.le_of_mul_le_mul_left hS4 (by omega)
    omega
#print axioms strip_active_count_numeric


theorem strip_active_count {ι : Type*} (Q : Finset ι) (p j T E : ℕ) (a c : ι→ℕ)
    (hp : 3≤p) (hj : 3*p≤j) (hj' : j≤4*p-3)
    (hT : T≤p/6+1) (hE : E+2≤j+T)
    (hmix : ∀ q∈Q,1≤a q ∧ 1≤c q)
    (hcost : (∑ q∈Q,mixedCost (a q) (c q))≤E)
    (hsupply : p*j≤∑ q∈Q,hubSupply p (a q) (c q)) :
    (∑ q∈Q,(a q+c q))≤j+p := by
  classical
  let U:=Q.filter fun q=>a q+c q≤p
  let V:=Q.filter fun q=>p<a q+c q
  have hU : U⊆Q := filter_subset _ _
  have hV : V⊆Q := filter_subset _ _
  have hdis : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    have h1:=(mem_filter.mp hq).2
    have h2:=(mem_filter.mp hq').2
    omega
  have hUV : U∪V=Q := by
    ext q
    simp only [U,V,mem_union,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      by_cases hle : a q+c q≤p
      · exact Or.inl ⟨h,hle⟩
      · exact Or.inr ⟨h,by omega⟩
  have hcard : U.card+V.card=Q.card := by rw [←card_union_of_disjoint hdis,hUV]
  have hsum : (∑ q∈U,mixedCost (a q) (c q))+(∑ q∈V,mixedCost (a q) (c q))=
    ∑ q∈Q,mixedCost (a q) (c q) := by rw [←sum_union hdis,hUV]
  have hUbound : U.card≤∑ q∈U,mixedCost (a q) (c q) := by
    calc
      _=∑ _q∈U,1 := by simp
      _≤_ := by
        apply sum_le_sum
        intro q hq
        have h:=hmix q (hU hq)
        simp [mixedCost,show 0<a q by omega,show 0<c q by omega]
        omega
  have hVbound : p*V.card≤∑ q∈V,mixedCost (a q) (c q) := by
    calc
      _=∑ _q∈V,p := by simp [Nat.mul_comm]
      _≤_ := by
        apply sum_le_sum
        intro q hq
        have h:=hmix q (hV hq)
        have h':=(mem_filter.mp hq).2
        simp [mixedCost,show 0<a q by omega,show 0<c q by omega]
        omega
  have hcount : U.card+p*V.card≤E := by omega
  have hgap : ∑ q∈Q,((2*p-1)*hubSupply p (a q) (c q)+
      if a q+c q≤p then (2*p-1)*(p-2) else 0)≤∑ q∈Q,2*p^2*mixedCost (a q) (c q) := by
    apply sum_le_sum
    intro q hq
    have hh:=hmix q hq
    simpa [show 0<a q by omega,show 0<c q by omega] using hub_gap_scaled p (a q) (c q) hp
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter] at hgap
  change (2*p-1)*(∑ q∈Q,hubSupply p (a q) (c q))+
    (∑ q∈U,(2*p-1)*(p-2))≤2*p^2*(∑ q∈Q,mixedCost (a q) (c q)) at hgap
  simp only [sum_const,nsmul_eq_mul] at hgap
  have h1:=Nat.mul_le_mul_left (2*p-1) hsupply
  have h2:=Nat.mul_le_mul_left (2*p^2) hcost
  have hg : (2*p-1)*(p*j+(p-2)*U.card)≤2*p^2*E := by nlinarith only [hgap,h1,h2]
  have hnum:=strip_active_count_numeric hp hj hj' hT hE hcount hg
  have hEq : (∑ q∈Q,(a q+c q))=(∑ q∈Q,mixedCost (a q) (c q))+Q.card := by
    calc
      _=∑ q∈Q,(mixedCost (a q) (c q)+1) := by
        apply sum_congr rfl
        intro q hq
        have h:=hmix q hq
        simp [mixedCost,show 0<a q by omega,show 0<c q by omega]
        omega
      _=_ := by simp [sum_add_distrib]
  omega
#print axioms strip_active_count


theorem strip_active_mixed_bound {ι : Type*} (Q : Finset ι) (p j T E : ℕ) (a c : ι→ℕ)
    (hp : 3≤p) (hj : 3*p≤j) (hj' : j≤4*p-3)
    (hT : T≤p/6+1) (hE : E+2≤j+T)
    (hcost : (∑ q∈Q,mixedCost (a q) (c q))≤E)
    (hsupply : p*j≤∑ q∈Q,hubSupply p (a q) (c q)) :
    let U:=Q.filter fun q=>0<a q ∧ 0<c q
    (∑ q∈U,(a q+c q))≤j+p := by
  classical
  dsimp only
  let U:=Q.filter fun q=>0<a q ∧ 0<c q
  have hsub : U⊆Q := filter_subset _ _
  have hcost' : (∑ q∈U,mixedCost (a q) (c q))≤E :=
    le_trans (sum_le_sum_of_subset hsub) hcost
  have hEq : (∑ q∈U,hubSupply p (a q) (c q))=∑ q∈Q,hubSupply p (a q) (c q) := by
    apply sum_subset hsub
    intro q hq hqu
    have hh : ¬(0<a q ∧ 0<c q) := fun h=>hqu (mem_filter.mpr ⟨hq,h⟩)
    by_cases ha : a q=0
    · simp [hubSupply,ha]
    · have hc : c q=0 := by omega
      simp [hubSupply,hc]
  exact strip_active_count U p j T E a c hp hj hj' hT hE
    (fun q hq=>⟨(mem_filter.mp hq).2.1,(mem_filter.mp hq).2.2⟩) hcost' (hEq ▸ hsupply)

noncomputable def activeRoots (A : Fin n→Fin n→Bool) (b : Fin n) (X R : Finset (Fin n)) : Finset (Fin n) :=
    (roots A b (X∪R)).filter fun q=>0<(X∩comp A b q).card ∧ 0<(R∩comp A b q).card

noncomputable def activeSingles (A : Fin n→Fin n→Bool) (b : Fin n) (X R : Finset (Fin n)) : Finset (Fin n) :=
    (activeRoots A b X R).biUnion fun q=>(X∪R)∩comp A b q

theorem activeSingles_count {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hXR : Disjoint X R) :
    (activeSingles A b X R).card=∑ q∈activeRoots A b X R,((X∩comp A b q).card+(R∩comp A b q).card) := by
  classical
  let U:=activeRoots A b X R
  let C:=fun q=>(X∪R)∩comp A b q
  have hDis : (↑U : Set (Fin n)).PairwiseDisjoint C := by
    intro x hx y hy hne
    change Disjoint (C x) (C y)
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hxz := (comp_mem.mp (mem_inter.mp hz).2).2
    have hyz := (comp_mem.mp (mem_inter.mp hz').2).2
    exact hne (root_sep hs (mem_filter.mp hx).1 (mem_filter.mp hy).1 (hxz.trans (reach_symm hs hyz)))
  change (U.biUnion C).card=_
  rw [card_biUnion hDis]
  apply sum_congr rfl
  intro q hq
  dsimp [C]
  rw [union_inter_distrib_right,card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact Finset.disjoint_left.mp hXR (mem_inter.mp hz).1 (mem_inter.mp hz').1

theorem activeSingles_bound {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} {p j T E : ℕ}
    (hs : ∀ x y,A x y=A y x) (hXR : Disjoint X R)
    (hp : 3≤p) (hj : 3*p≤j) (hj' : j≤4*p-3)
    (hT : T≤p/6+1) (hE : E+2≤j+T)
    (hcost : (∑ q∈roots A b (X∪R),mixedCost (X∩comp A b q).card (R∩comp A b q).card)≤E)
    (hsupply : p*j≤∑ q∈roots A b (X∪R),hubSupply p (X∩comp A b q).card (R∩comp A b q).card) :
    (activeSingles A b X R).card≤j+p := by
  rw [activeSingles_count hs hXR]
  exact strip_active_mixed_bound (roots A b (X∪R)) p j T E
    (fun q=>(X∩comp A b q).card) (fun q=>(R∩comp A b q).card) hp hj hj' hT hE hcost hsupply

theorem inactive_X_zero {A : Fin n→Fin n→Bool} {b x : Fin n} {X R : Finset (Fin n)} {p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hxb : x≠b) (hx : x∈X)
    (hn : x∉activeSingles A b X R) (f : ℕ)
    (hcap : f≤min p (R∩comp A b x).card) : f=0 := by
  classical
  obtain ⟨q,hq,hxq⟩:=root_exists hs (mem_erase.mpr ⟨hxb,mem_union.mpr (Or.inl hx)⟩)
  have he := comp_eq_of_reach hs hxq
  have hxC : x∈comp A b q := comp_mem.mpr ⟨hxb,reach_symm hs hxq⟩
  have hpos : 0<(X∩comp A b q).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxC⟩⟩
  have hz : (R∩comp A b q).card=0 := by
    by_contra! hz
    exact hn (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,hpos,Nat.pos_of_ne_zero hz⟩,mem_inter.mpr ⟨mem_union.mpr (Or.inl hx),hxC⟩⟩)
  rw [he,hz] at hcap
  simp at hcap
  omega
#print axioms strip_active_mixed_bound
#print axioms activeSingles_count
#print axioms activeSingles_bound
#print axioms inactive_X_zero


theorem activeSingles_symm (A : Fin n→Fin n→Bool) (b : Fin n) (X R : Finset (Fin n)) :
    activeSingles A b X R=activeSingles A b R X := by
  classical
  unfold activeSingles activeRoots
  simp only [union_comm R X]
  congr 1
  ext q
  simp only [mem_filter]
  tauto

theorem inactive_R_zero {A : Fin n→Fin n→Bool} {b x : Fin n} {X R : Finset (Fin n)} {p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hxb : x≠b) (hx : x∈R)
    (hn : x∉activeSingles A b X R) (f : ℕ)
    (hcap : f≤min p (X∩comp A b x).card) : f=0 := by
  rw [activeSingles_symm] at hn
  exact inactive_X_zero hs hxb hx hn f hcap

theorem activeSingles_subset {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} :
    activeSingles A b X R⊆X∪R := by
  classical
  intro x hx
  obtain ⟨q,_,hx⟩:=mem_biUnion.mp hx
  exact (mem_inter.mp hx).1

theorem active_double_retained {A B : Fin n→Fin n→Bool} {b v : Fin n} {X R P : Finset (Fin n)} {j p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hbX : b∉X) (hbR : b∉R) (hv : v∈P)
    (hX : ∀ x∈X,(nbr B x∩P).card≤min p (R∩comp A b x).card)
    (hR : ∀ y∈R,(nbr B y∩P).card≤min p (X∩comp A b y).card)
    (hD : j≤(nbr B v∩(R∪X)).card) :
    j≤(nbr B v∩activeSingles A b X R).card := by
  classical
  have he : nbr B v∩(R∪X)=nbr B v∩activeSingles A b X R := by
    ext x
    simp only [mem_inter]
    constructor
    · intro ⟨hvx,hx⟩
      refine ⟨hvx,?_⟩
      by_contra hn
      have hxv : B x v=true := by rw [hsB x v]; exact (mem_filter.mp hvx).2
      have hpos : 0<(nbr B x∩P).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxv⟩,hv⟩⟩
      rcases mem_union.mp hx with hxR|hxX
      · have hxne : x≠b := fun h=>hbR (h ▸ hxR)
        have hz:=inactive_R_zero hs hxne hxR hn _ (hR x hxR)
        omega
      · have hxne : x≠b := fun h=>hbX (h ▸ hxX)
        have hz:=inactive_X_zero hs hxne hxX hn _ (hX x hxX)
        omega
    · intro ⟨hvx,hx⟩
      exact ⟨hvx,by rw [union_comm]; exact activeSingles_subset hx⟩
  rw [←he]
  exact hD
#print axioms inactive_R_zero
#print axioms activeSingles_subset
#print axioms active_double_retained


theorem active_double_partner_cap {A B : Fin n→Fin n→Bool} {b v : Fin n} {X R : Finset (Fin n)} {p j : ℕ}
    (hcount : (activeSingles A b X R).card≤j+p)
    (hD : j≤(nbr B v∩activeSingles A b X R).card) :
    (activeSingles A b X R\nbr B v).card≤p := by
  classical
  rw [Finset.card_sdiff]
  omega
#print axioms active_double_partner_cap
theorem hub_active_strip_constraints {k d p m r T : ℕ} {A B : Fin k→Fin k→Bool} {D : Finset (Fin k)} {b : Fin k}
    (hk : k=d+p+r) (hb : b∈D) (hD : D.card=d) (hd : 1≤d) (hp : 1≤p) (hm : 1≤m)
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hl : ∀ x,A x x=false) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hDegD : ∀ x∈D,GraphClassRows.d B x=r)
    (hDegL : ∀ x∉D,GraphClassRows.d B x=d)
    (hcover : ∀ x y,x∈D → B x y=false → near A x y)
    (he : (edgeSet A).card+2=k+m) (hfull : GraphClassRows.d A b=d+p-1)
    (hAdj : ∀ x∈D.erase b,A b x=true)
    (hp3 : 3≤p) (hj : 3*p≤d+1-p) (hj' : d+1-p≤4*p-3)
    (hT : T≤p/6+1) (hcheap : m+r≤d+1-p+T-1) :
    let X:=D.erase b
    let R:=nonnbr A b

    let P:=nbr A b\X
    let S:=activeSingles A b X R
    S.card≤d+1-p+p ∧
    (∀ x∈X,x∉S → (nbr B x∩P).card=0) ∧
    (∀ y∈R,y∉S → (nbr B y∩P).card=0) ∧
    ∀ v∈P,d+1-p≤(nbr B v∩S).card ∧ (S\nbr B v).card≤p := by
  classical
  dsimp only
  let X:=D.erase b
  let R:=nonnbr A b
  let P:=nbr A b\X
  obtain ⟨hXC,hRC,hPC,hBR,hRX,hRP,hXP,hpart⟩:=hub_split hk hb hD hl hlB hdis (hDegD b hb) hfull hAdj
  change X.card=d-1 at hXC
  change R.card=r at hRC
  change P.card=p at hPC
  change nbr B b=R at hBR
  change Disjoint R X at hRX
  change Disjoint R P at hRP
  change Disjoint X P at hXP
  change univ.erase b=(R∪X)∪P at hpart
  have hbX : b∉X := by simp [X]
  have hbR : b∉R := by simp [R,nonnbr]
  have hbP : b∉P := by simp [P,nbr,hl]
  have hRD : ∀ y∈R,y∉D := by
    intro y hy hyD
    have hne : y≠b := by intro h; subst y; exact hbR hy
    exact Finset.disjoint_left.mp hRX hy (mem_erase.mpr ⟨hne,hyD⟩)
  have hPD : ∀ y∈P,y∉D := by
    intro y hy hyD
    have hne : y≠b := by intro h; subst y; exact hbP hy
    exact Finset.disjoint_left.mp hXP (mem_erase.mpr ⟨hne,hyD⟩) hy
  have hPb : ∀ y∈P,B y b=false := by
    intro y hy; rw [hsB y b]
    exact hdis b y (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hRb : ∀ y∈R,B y b=true := by
    intro y hy; rw [hsB y b]
    rw [←hBR] at hy
    exact (mem_filter.mp hy).2
  have hdis' : Disjoint (R∪X) P := disjoint_union_left.mpr ⟨hRP,hXP⟩
  have hdem := hub_demand hp hPC hsB hlB (fun y hy=>hDegL y (hPD y hy)) hPb hdis' hpart
  rw [sum_union hRX] at hdem
  have hdem' : p*(d+1-p)≤(∑ x∈X,(nbr B x∩P).card)+(∑ y∈R,(nbr B y∩P).card) := by omega
  have hX : ∀ x∈X,(nbr B x∩P).card≤min p (R∩comp A b x).card := by
    intro x hx
    exact supply_X hs (mem_erase.mp hx).1 (hDegD x (mem_erase.mp hx).2) hRC hPC hRP (fun y=>hcover x y (mem_erase.mp hx).2)
  have hR : ∀ y∈R,(nbr B y∩P).card≤min p (X∩comp A b y).card := by
    intro y hy
    exact supply_R hs hsB hy (hRb y hy) (hDegL y (hRD y hy)) hd hXC hPC hbX hbP hXP
      (fun x hx=>hcover x y (mem_erase.mp hx).2)
  have hSupply := aggregate_supply hs hbX hbR (fun x=>(nbr B x∩P).card) hdem' hX hR
  have hCost := hub_edge_cost_bound hk hs hl hRX.symm he hfull hm hp

  have hbudget : (∑ q∈roots A b (X∪R),mixedCost (X∩comp A b q).card (R∩comp A b q).card)≤m+r-1 := by omega
  have hE : m+r-1+2≤d+1-p+T := by omega
  have hcount:=activeSingles_bound hs hRX.symm hp3 hj hj' hT hE hbudget hSupply
  refine ⟨hcount,?_,?_,?_⟩
  · intro x hx hn
    exact inactive_X_zero hs (mem_erase.mp hx).1 hx hn _ (hX x hx)
  · intro y hy hn
    have hyb : y≠b := fun h=>hbR (h ▸ hy)
    exact inactive_R_zero hs hyb hy hn _ (hR y hy)
  · intro v hv
    have hD := hub_double_demand hlB hRX hRP hXP hpart hPC hv (hDegL v (hPD v hv)) (hPb v hv)
    have hD' := active_double_retained hs hsB hbX hbR hv hX hR hD
    exact ⟨hD',active_double_partner_cap hcount hD'⟩
#print axioms hub_active_strip_constraints

end WindowStructure
