import StripMultiSupply
open Finset
namespace WindowStructure
theorem stripMulti_vertex_supply {V I : Type*} [DecidableEq V] [DecidableEq I]
    (S : Finset V) (C : Finset I) (col : V→I) (P : I→ℕ)
    (w : V→ℤ) (Q : V→V→Prop) [DecidableRel Q] {p q : ℕ} {a b:I}
    (hp : 1≤p) (hS : S.Nonempty) (ha:a∈C) (hb:b∈C) (hab:a≠b)
    (hc : ∀ v∈S,col v∈C)
    (hP : ∀ i∈C,P i≤p) (hPsum : ∑ i∈C,P i≤2*p)
    (hother : ∀ i∈C,i≠a→i≠b→P i≤q)
    (hcap : ∀ v∈S,w v≤(P (col v):ℤ))
    (hnear : ∀ v∈S,w v≤((S.filter (fun u=>col u≠col v ∧ Q v u)).card:ℤ)) :
    (∑ v∈S,w v).toNat≤stripMultiU p q S.card := by
  let n:=fun i=>(S.filter (fun v=>col v=i)).card
  have hsum : ∑ i∈C,n i=S.card := by
    simpa [n] using (sum_fiberwise_of_maps_to hc (fun _:V=>(1:ℕ)))
  have hlocal : ∀ v∈S,w v≤((min (P (col v)) (S.card-n (col v)):ℕ):ℤ) := by
    intro v hv
    have hsub : S.filter (fun u=>col u≠col v ∧ Q v u) ⊆ S \ S.filter (fun u=>col u=col v) := by
      intro u hu
      obtain ⟨huS,huNe,_⟩ := mem_filter.mp hu
      exact mem_sdiff.mpr ⟨huS,fun h=>huNe (mem_filter.mp h).2⟩
    have hcc:=card_le_card hsub
    rw [card_sdiff_of_subset (filter_subset _ _)] at hcc
    have hA : w v≤(P (col v):ℤ) := hcap v hv
    have hB : w v≤((S.card-n (col v):ℕ):ℤ) := (hnear v hv).trans (by exact_mod_cast hcc)
    by_cases hm : P (col v)≤S.card-n (col v)
    · rw [min_eq_left hm]; exact hA
    · rw [min_eq_right (by omega)]; exact hB
  have hf : ∑ v∈S,w v≤(∑ i∈C,n i*min (P i) (S.card-n i):ℕ) := by
    rw [←sum_fiberwise_of_maps_to hc w]
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro i hi
    calc
      _ ≤ ∑ v∈S.filter (fun v=>col v=i), ((min (P i) (S.card-n i):ℕ):ℤ) := by
        apply sum_le_sum
        intro v hv
        have h:=hlocal v (mem_filter.mp hv).1
        rw [(mem_filter.mp hv).2] at h
        exact h
      _ = _ := by simp [n]
  have hU:=stripMulti_component_supply C n P hp (card_pos.mpr hS) ha hb hab hP hPsum hother hsum
  have hInt : ∑ v∈S,w v≤(stripMultiU p q S.card:ℤ) := hf.trans (by exact_mod_cast hU)
  omega
#print axioms stripMulti_vertex_supply
theorem stripMulti_double_capacity {V I : Type*} [DecidableEq V] [DecidableEq I]
    (D : Finset V) (C : Finset I) (pair : V→Finset I) {a b:I}
    (hpair : ∀ v∈D,(pair v).card=2 ∧ pair v⊆C) :
    let P:=fun i=>(D.filter (fun v=>i∈pair v)).card
    let q:=D.card-(D.filter (fun v=>pair v={a,b})).card
    (∀ i∈C,P i≤D.card) ∧ (∑ i∈C,P i=2*D.card) ∧
    (∀ i∈C,i≠a→i≠b→P i≤q) := by
  dsimp only
  constructor
  · intro i hi; exact card_le_card (filter_subset _ _)
  constructor
  · calc
      _ = ∑ i∈C,∑ v∈D, (if i∈pair v then 1 else 0) := by
        apply sum_congr rfl
        intro i hi
        rw [←sum_filter,←card_eq_sum_ones]
      _ = ∑ v∈D,∑ i∈C, (if i∈pair v then 1 else 0) := sum_comm
      _ = ∑ v∈D,(pair v).card := by
        apply sum_congr rfl
        intro v hv
        rw [←sum_filter,←card_eq_sum_ones]
        congr 1
        ext i
        simp only [mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨(hpair v hv).2 h,h⟩⟩
      _ = _ := by
        rw [sum_congr rfl (fun v hv=>(hpair v hv).1)]
        simp [mul_comm]
  · intro i hi hia hib
    have hsub : D.filter (fun v=>i∈pair v) ⊆ D \ D.filter (fun v=>pair v={a,b}) := by
      intro v hv
      obtain ⟨hvD,hiv⟩:=mem_filter.mp hv
      apply mem_sdiff.mpr
      refine ⟨hvD,?_⟩
      intro h
      rw [(mem_filter.mp h).2] at hiv
      simp [hia,hib] at hiv
    have h:=card_le_card hsub
    rwa [card_sdiff_of_subset (filter_subset _ _)] at h
theorem stripMulti_pair_penalty {J : Type*} [DecidableEq J] (B : Finset J)
    (o : J→ℕ) {a:J} {p q:ℕ} (ha:a∈B)
    (hsum:∑ x∈B,o x=p) (hq:o a=p-q) (hqp:q≤p)
    (hmax:∀ x∈B,o x≤o a) :
    p*q≤(∑ x∈B,o x*(p-o x)) ∧ 2*q*(p-q)≤(∑ x∈B,o x*(p-o x)) := by
  constructor
  · calc
      p*q=(∑ x∈B,o x)*q := by rw [hsum]
      _=∑ x∈B,o x*q := sum_mul ..
      _≤_ := sum_le_sum (fun x hx=>Nat.mul_le_mul_left _ (by have := hmax x hx; omega))
  · have hs:=sum_erase_add B o ha
    have hs' : ∑ x∈B.erase a,o x=q := by omega
    have hle : ∀ x∈B.erase a,o x≤q := by
      intro x hx
      rw [←hs']
      exact single_le_sum (fun _ _=>Nat.zero_le _) hx
    have hj : (∑ x∈B.erase a,o x)*(p-q)≤∑ x∈B.erase a,o x*(p-o x) := by
      rw [sum_mul]
      exact sum_le_sum (fun x hx=>Nat.mul_le_mul_left _ (by have := hle x hx; omega))
    rw [hs'] at hj
    have hh:=sum_erase_add B (fun x=>o x*(p-o x)) ha
    have hqa:p-o a=q := by omega
    rw [hqa,hq] at hh
    nlinarith only [hj,hh]
#print axioms stripMulti_double_capacity
#print axioms stripMulti_pair_penalty
theorem stripMulti_signed_regroup {V I K : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq K]
    (S : Finset V) (C : Finset I) (col : V→I) (comp : V→K)
    (P : I→ℕ) (w : V→ℤ) (Q : V→V→Prop) [DecidableRel Q]
    {p r q penalty : ℕ} {a b:I}
    (hp:3≤p) (hr:p≤r) (hr':r≤2*p-3) (hqp:q≤p)
    (ha:a∈C) (hb:b∈C) (hab:a≠b)
    (hc:∀ v∈S,col v∈C)
    (hP:∀ i∈C,P i≤p) (hPsum:∑ i∈C,P i≤2*p)
    (hother:∀ i∈C,i≠a→i≠b→P i≤q)
    (hcap:∀ v∈S,w v≤(P (col v):ℤ))
    (hnear:∀ v∈S,w v≤((S.filter (fun u=>comp u=comp v ∧ col u≠col v ∧ Q v u)).card:ℤ))
    (hdemand:(p*(2*p+r)+penalty:ℕ)≤∑ v∈S,w v)
    (hpen1:p*q≤penalty) (hpen2:2*q*(p-q)≤penalty)
    (hE : ∑ k∈S.image comp,max 1 ((S.filter (fun v=>comp v=k)).card-1)≤2*p+r+HubEndpointCheck.strip p (2*p+r)-2) :
    let Y:=(S.filter (fun v=>col v≠a ∧ col v≠b)).card
    2*q≤p ∧ 4*S.card≤4*(2*p+r)+3*p ∧ Y≤p+1-q ∧ Y≤2*(p-q) := by
  dsimp only
  let B:=S.image comp
  let T:=fun k=>S.filter (fun v=>comp v=k)
  let f:=fun k=>(∑ v∈T k,w v).toNat
  let s:=fun k=>(T k).card
  let Y:=(S.filter (fun v=>col v≠a ∧ col v≠b)).card
  have hm:∀ v∈S,comp v∈B := fun v hv=>mem_image_of_mem _ hv
  have hsum : ∑ k∈B,s k=S.card := by
    simpa [s,T] using (sum_fiberwise_of_maps_to hm (fun _:V=>(1:ℕ)))
  have hlocal : ∀ k∈B,1≤s k ∧ f k≤stripMultiU p q (s k) := by
    intro k hk
    obtain ⟨v,hv,hvk⟩:=mem_image.mp hk
    have hne:(T k).Nonempty := ⟨v,mem_filter.mpr ⟨hv,hvk⟩⟩
    refine ⟨card_pos.mpr hne,?_⟩
    apply stripMulti_vertex_supply (T k) C col P w Q (by omega) hne ha hb hab
    · intro u hu; exact hc u (mem_filter.mp hu).1
    · exact hP
    · exact hPsum
    · exact hother
    · intro u hu; exact hcap u (mem_filter.mp hu).1
    · intro u hu
      obtain ⟨huS,huc⟩:=mem_filter.mp hu
      have hh := hnear u huS
      rw [huc] at hh
      have heq : S.filter (fun v=>comp v=k ∧ col v≠col u ∧ Q u v)=(T k).filter (fun v=>col v≠col u ∧ Q u v) := by
        ext v; simp [T,and_assoc]
      rwa [heq] at hh
  have hF : (∑ v∈S,w v)≤((∑ k∈B,f k):ℕ) := by
    rw [←sum_fiberwise_of_maps_to hm w,Nat.cast_sum]
    apply sum_le_sum
    intro k hk
    change (∑ v∈T k,w v)≤(f k:ℤ)
    dsimp [f]
    omega
  have hbig : p<2*q→p*(2*p+r+q)≤∑ k∈B,f k := by
    intro _
    have h : p*(2*p+r+q)≤p*(2*p+r)+penalty := by rw [Nat.mul_add]; omega
    exact Int.ofNat_le.mp ((Int.ofNat_le.mpr h).trans (hdemand.trans hF))
  have hsmall : 2*q≤p→p*(2*p+r)+2*q*(p-q)≤∑ k∈B,f k := by
    intro _
    exact_mod_cast (show ((p*(2*p+r)+2*q*(p-q):ℕ):ℤ)≤((∑ k∈B,f k:ℕ):ℤ) by
      have h:=Nat.add_le_add_left hpen2 (p*(2*p+r))
      exact (Int.ofNat_le.mpr h).trans (hdemand.trans hF))
  have hY' : ∑ v∈S,w v+((p-q)*Y:ℕ)≤(p*S.card:ℕ) := by
    have hfun : ∀ v∈S,w v+(if col v≠a ∧ col v≠b then ((p-q:ℕ):ℤ) else 0)≤(p:ℤ) := by
      intro v hv
      split_ifs with h
      · have hh : w v≤(q:ℤ) := (hcap v hv).trans (by exact_mod_cast hother (col v) (hc v hv) h.1 h.2)
        zify [hqp] at *; omega
      · have hh : w v≤(p:ℤ) := (hcap v hv).trans (by exact_mod_cast hP (col v) (hc v hv))
        omega
    have hs:=sum_le_sum hfun
    rw [sum_add_distrib] at hs
    simp only [sum_const,nsmul_eq_mul] at hs
    rw [←sum_filter] at hs
    simp only [sum_const,nsmul_eq_mul] at hs
    change (∑ v∈S,w v)+(Y:ℤ)*(↑(p-q):ℤ)≤(S.card:ℤ)*p at hs
    push_cast
    nlinarith only [hs]
  have hY : p*(2*p+r)+2*q*(p-q)+(p-q)*Y≤p*(∑ k∈B,s k) := by
    rw [hsum]
    have h:=Nat.add_le_add_left hpen2 (p*(2*p+r))
    exact_mod_cast (show ((p*(2*p+r)+2*q*(p-q)+(p-q)*Y:ℕ):ℤ)≤((p*S.card:ℕ):ℤ) by
      have h1 : ((p*(2*p+r)+2*q*(p-q):ℕ):ℤ)≤∑ v∈S,w v := (Int.ofNat_le.mpr h).trans hdemand
      rw [Nat.cast_add]
      linarith only [h1,hY'])
  have h:=stripMulti_all_bounds B s f hp hr hr' hlocal hE hbig hsmall hY
  simpa [hsum,Y] using h
#print axioms stripMulti_signed_regroup
end WindowStructure
