import HubPadComplete
open Finset Classical GraphClassRows WindowStructure
namespace ShapeANoHub
variable {n d p m r e : ℕ}
theorem high_forces_hub (A B : Fin n→Fin n→Bool) (D:Finset (Fin n))
    (hp:2≤p) (hn:n=d+p+r) (hD:D.card=d)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hlB:∀ x,B x x=false) (hdis:∀ x y,A x y=true→B x y=false)
    (hB:∀ x∈D,GraphClassRows.d B x=r)
    (hcover:∀ x y,x∈D→B x y=false→near A x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun x y=>edgeLabel x y∈edgeSet A) a b)
    (he:(edgeSet A).card+2=n+m) (hsmall:m+r+e<d-1)
    {b:Fin n} (hb:b∈D) (hhigh:m+r+e<GraphClassRows.d A b) :
    GraphClassRows.d A b=d+p-1 ∧ ∀ x∈D.erase b,A b x=true := by
  let isD : Fin n→Bool := fun x=>decide (x∈D)
  have hB' : ∀ x,isD x=true→GraphClassRows.d B x=r := by
    intro x hx
    exact hB x (by simpa [isD] using hx)
  have hcover' : ∀ x y,isD x=true→B x y=false→near A x y := by
    intro x y hx h
    exact hcover x y (by simpa [isD] using hx) h
  have hAdj := high_D_all_D_adj hp hn hs hl hB' hcover' he (by omega : m+r<GraphClassRows.d A b)
  have hAdj' : ∀ x∈D.erase b,A b x=true := by
    intro x hx
    exact hAdj x (by simpa [isD] using (mem_erase.mp hx).2) (mem_erase.mp hx).1
  rcases lemmaA_transfer hn hb hD hs hl hlB hdis hB hcover hconn hAdj' he with h|h
  · exact ⟨h,hAdj'⟩
  · omega
#print axioms high_forces_hub

theorem slot_with_slack (B:Fin n→Fin n→Bool) (D L:Finset (Fin n))
    (hp:1≤p) (hD:D.card=d) (hL:L.card=p+r)
    (hDL:Disjoint D L) (hpart:D∪L=univ)
    (hs:∀ x y,B x y=B y x) (hl:∀ x,B x x=false)
    (hB:∀ x∈D,GraphClassRows.d B x=r)
    (hLdeg:∀ x∈L,d≤GraphClassRows.d B x+e) :
    p*(d+1-p)≤(r+e)*(2*p+(r+e)-1) := by
  have hupper : (∑ x∈D,(nbr B x∩L).card)≤d*r := by
    calc
      _≤∑ x∈D,r := by
        apply sum_le_sum
        intro x hx
        rw [←hB x hx,←nbr_card]
        exact card_le_card inter_subset_left
      _=d*r := by simp [hD]
  have hlower : ∀ y∈L,d+1≤(nbr B y∩D).card+(p+r)+e := by
    intro y hy
    have heq : nbr B y=(nbr B y∩D)∪(nbr B y∩L) := by
      ext z
      have hz:z∈D∪L:=by rw [hpart]; simp
      simp only [mem_union,mem_inter] at *
      tauto
    have hdis : Disjoint (nbr B y∩D) (nbr B y∩L) := by
      rw [Finset.disjoint_left] at hDL ⊢
      intro z hz hz'
      exact hDL (mem_inter.mp hz).2 (mem_inter.mp hz').2
    have hcount:=congrArg Finset.card heq
    rw [nbr_card,card_union_of_disjoint hdis] at hcount
    have hsub : nbr B y∩L⊆L.erase y := by
      intro z hz
      have hzz: z≠y:=by intro he; subst z; have hh: y∈nbr B y := (mem_inter.mp hz).1; simp [nbr,hl] at hh
      exact mem_erase.mpr ⟨hzz,(mem_inter.mp hz).2⟩
    have hcard:=card_le_card hsub
    rw [card_erase_of_mem hy,hL] at hcard
    have hh:=hLdeg y hy
    omega
  have hsum := sum_le_sum hlower
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hL] at hsum
  rw [←crossF_count D L hs] at hsum
  have hraw:(p+r)*(d+1)≤d*r+(p+r)*(p+r)+(p+r)*e:=by nlinarith only [hsum,hupper]
  by_cases h : d+1≤p
  · simp [Nat.sub_eq_zero_of_le h]
  · have hpd:p≤d+1:=by omega
    have hEq:p*(d+1-p)+p*p=p*(d+1):=by rw [←Nat.mul_add,Nat.sub_add_cancel hpd]
    have hEq2:(r+e)*(2*p+(r+e)-1)+(r+e)=(r+e)*(2*p+(r+e)):=by
      calc
        _=(r+e)*(2*p+(r+e)-1)+(r+e)*1:=by simp
        _=_:=by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 1≤2*p+(r+e))]
    have h1:p*e≥e:=by simpa using Nat.mul_le_mul_right e hp
    have h2:0≤r*e:=Nat.zero_le _
    have h3:0≤e*e:=Nat.zero_le _
    nlinarith only [hraw,hEq,hEq2,h1,h2,h3]
#print axioms slot_with_slack
theorem local_neighbour_sum (A B:Fin n→Fin n→Bool) (x:Fin n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hB:GraphClassRows.d B x=r) (hnear:∀ y,B x y=false→near A x y) :
    n-r-1≤∑ z∈nbr A x,GraphClassRows.d A z := by
  let N:=nbr A x
  let T:=fun z:Fin n=>insert z ((nbr A z).erase x)
  have hCover:univ\nbr B x⊆insert x (N.biUnion T) := by
    intro y hy
    have hyB:B x y=false:=by simpa [nbr] using (mem_sdiff.mp hy).2
    rcases hnear y hyB with he|h|⟨z,hxz,hzy⟩
    · subst y; simp
    · have hyN:y∈N:=by simp [N,nbr,h]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,hyN,mem_insert_self _ _⟩)
    · by_cases he:y=x
      · subst y; simp
      · have hzN:z∈N:=by simp [N,nbr,hxz]
        have hyT:y∈T z:=mem_insert_of_mem (mem_erase.mpr ⟨he,by simp [nbr,hzy]⟩)
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,hzN,hyT⟩)
  have hcardT : ∀ z∈N,(T z).card=GraphClassRows.d A z := by
    intro z hz
    have hAxz:A x z=true:=by simpa [N,nbr] using hz
    have hxZ:x∈nbr A z:=by simp [nbr,hs z x,hAxz]
    have hznot:z∉(nbr A z).erase x:=by simp [nbr,hl]
    dsimp [T]
    rw [card_insert_of_notMem hznot,card_erase_of_mem hxZ,nbr_card]
    have hh:=card_pos.mpr ⟨x,hxZ⟩
    rw [nbr_card] at hh
    omega
  have hc:=card_le_card hCover
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,nbr_card,hB] at hc
  have hb:=card_biUnion_le (s:=N) (t:=T)
  have hi:=card_insert_le (s:=N.biUnion T) (a:=x)
  rw [sum_congr rfl hcardT] at hb
  change (N.biUnion T).card≤∑ z∈nbr A x,GraphClassRows.d A z at hb
  omega
#print axioms local_neighbour_sum

theorem degree_L_cap (A B:Fin n→Fin n→Bool) {y:Fin n}
    (hn:n=d+p+r) (hl:∀ x,A x x=false) (hlB:∀ x,B x x=false)
    (hdis:∀ x y,A x y=true→B x y=false)
    (hL:d≤GraphClassRows.d B y+e) :
    GraphClassRows.d A y≤p+r+e-1 := by
  have hD:Disjoint (nbr A y) (nbr B y) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hA:A y z=true:=by simpa [nbr] using hz
    simp [nbr,hdis _ _ hA] at hz'
  have hsub:nbr A y∪nbr B y⊆univ.erase y:=by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · have h:z≠y:=by intro he; subst z; simp [nbr,hl] at hz
      simp [h]
    · have h:z≠y:=by intro he; subst z; simp [nbr,hlB] at hz
      simp [h]
  have hc:=card_le_card hsub
  rw [card_union_of_disjoint hD,nbr_card,nbr_card,card_erase_of_mem (mem_univ y),card_univ,Fintype.card_fin] at hc
  have hn0:=Fin.pos y
  omega
#print axioms degree_L_cap
theorem no_hub_frame (A B:Fin n→Fin n→Bool) (D L:Finset (Fin n))
    (hd:4≤d) (hp:2≤p) (hn:n=d+p+r) (hD:D.card=d) (hL:L.card=p+r)
    (hDL:Disjoint D L) (hpart:D∪L=univ)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hsB:∀ x y,B x y=B y x) (hlB:∀ x,B x x=false)
    (hdis:∀ x y,A x y=true→B x y=false)
    (hB:∀ x∈D,GraphClassRows.d B x=r)
    (hLB:∀ x∈L,d≤GraphClassRows.d B x+e)
    (hcover:∀ x y,x∈D→B x y=false→near A x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun x y=>edgeLabel x y∈edgeSet A) a b)
    (he:(edgeSet A).card+2=n+m) (hsmall:m+r+e<d-1)
    (hlow:p+r+e-1<d+p-1)
    (hno:∀ b∈D,GraphClassRows.d A b≠d+p-1) :
    (∀ x∈D,2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+(r+e)) ∧
    (∀ y∈L,GraphClassRows.d A y≤p+(r+e)-1) ∧
    (∀ x∈D,d+p-1≤∑ z∈nbr A x,GraphClassRows.d A z) ∧
    p*(d+1-p)≤(r+e)*(2*p+(r+e)-1) := by
  have hcapD:∀ x∈D,GraphClassRows.d A x≤m+r+e:=by
    intro x hx
    by_contra! hh
    exact hno x hx (high_forces_hub A B D hp hn hD hs hl hlB hdis hB hcover hconn he hsmall hx hh).1
  have hcapL:∀ y∈L,GraphClassRows.d A y≤p+r+e-1:=fun y hy=>degree_L_cap A B hn hl hlB hdis (hLB y hy)
  have hsum:∀ x∈D,d+p-1≤∑ z∈nbr A x,GraphClassRows.d A z:=by
    intro x hx
    have hh:=local_neighbour_sum A B x hs hl (hB x hx) (fun y=>hcover x y hx)
    omega
  have hmin:∀ x∈D,2≤GraphClassRows.d A x:=by
    intro x hx
    by_contra! h
    have hpos:=connected_positive (A:=A) hs hl (by omega : 2≤n) hconn x
    have hcard:(nbr A x).card=1:=by rw [nbr_card]; omega
    obtain ⟨y,hy⟩:=card_eq_one.mp hcard
    have hsumx:=hsum x hx
    rw [hy,sum_singleton] at hsumx
    have hyU:y∈D∪L:=by rw [hpart]; simp
    rcases mem_union.mp hyU with hyD|hyL
    · have hh:=hcapD y hyD; omega
    · have hh:=hcapL y hyL; omega
  refine ⟨fun x hx=>⟨hmin x hx,by have hh:=hcapD x hx; omega⟩,fun y hy=>by have hh:=hcapL y hy; omega,hsum,?_⟩
  exact slot_with_slack B D L (by omega) hD hL hDL hpart hsB hlB hB hLB
#print axioms no_hub_frame
end ShapeANoHub
