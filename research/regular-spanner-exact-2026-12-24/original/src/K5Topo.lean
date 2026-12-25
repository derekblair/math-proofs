import K5Hubs
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem k5_zero_neighbours
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (W U:Finset (Fin n))
    (h:Fin n→ℕ) (a b:Fin n)
    (hUW:U⊆W) (ha:a∈U) (hb:b∈U) (ha1:h a=1) (hb1:h b=1)
    (hrest:∀ q∈W,q≠a→q≠b→h q=0)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=5)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W) (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U)) :
    ∀ x∈U\({a,b}:Finset (Fin n)),(nbr A x∩W).card=2 ∧
      nbr A x∩W⊆U ∧ (a∈nbr A x∩W∨b∈nbr A x∩W) := by
  intro x hx
  have hxU:x∈U:=(mem_sdiff.mp hx).1
  have hxW:=hUW hxU
  have hxne: x≠a∧x≠b:=by
    have hh: x∉({a,b}:Finset (Fin n)):=(mem_sdiff.mp hx).2
    simpa using hh
  have hx0:=hrest x hxW hxne.1 hxne.2
  have hxcard:(nbr A x∩W).card=2:=by rw [hdeg x hxW,hx0]; simp [indicator,hxU]
  have hneed:=ShapeANoHub.W_neighbour_sum A Q W x hxW hs hl (hQloop x) (hQdeg x) (hQW x hxU) (hQnear x hxU)
  obtain ⟨v,w,hvw,hN⟩:=card_eq_two.mp hxcard
  have hvW:v∈W:=(mem_inter.mp (show v∈nbr A x∩W by rw [hN]; simp)).2
  have hwW:w∈W:=(mem_inter.mp (show w∈nbr A x∩W by rw [hN]; simp)).2
  have hcap:∀ y∈W,h y≤1:=by
    intro y hy
    by_cases h:y=a
    · simp [h,ha1]
    · by_cases h':y=b
      · simp [h',hb1]
      · simp [hrest y hy h h']
  have hnot:∀ y∈W,y∉U→h y=0:=by
    intro y hy hyU
    exact hrest y hy (fun he=>hyU (he.symm ▸ ha)) (fun he=>hyU (he.symm ▸ hb))
  rw [hN,sum_pair hvw,hdeg v hvW,hdeg w hwW] at hneed
  have hvU:v∈U:=by
    by_contra hvU
    have h0:=hnot v hvW hvU
    have hh:=hcap w hwW
    by_cases hwU:w∈U <;> simp [indicator,hvU,hwU] at hneed <;> omega
  have hwU:w∈U:=by
    by_contra hwU
    have h0:=hnot w hwW hwU
    have hh:=hcap v hvW
    simp [indicator,hvU,hwU] at hneed
    omega
  refine ⟨hxcard,?_,?_⟩
  · rw [hN]
    intro y hy
    rcases mem_insert.mp hy with he|he
    · exact he.symm ▸ hvU
    · exact (mem_singleton.mp he).symm ▸ hwU
  · by_contra! hh
    have hvne:v≠a∧v≠b:=by
      constructor
      · intro he; exact hh.1 (by rw [hN,←he]; simp)
      · intro he; exact hh.2 (by rw [hN,←he]; simp)
    have hwne:w≠a∧w≠b:=by
      constructor
      · intro he; exact hh.1 (by rw [hN,←he]; simp)
      · intro he; exact hh.2 (by rw [hN,←he]; simp)
    have hv0:=hrest v hvW hvne.1 hvne.2
    have hw0:=hrest w hwW hwne.1 hwne.2
    simp [indicator,hvU,hwU,hv0,hw0] at hneed
#print axioms k5_zero_neighbours
theorem k5_single_hub_other
    (A:Fin n→Fin n→Bool) (W U:Finset (Fin n)) (a b:Fin n)
    (hUW:U⊆W) (ha:a∈U) (_hb:b∈U) (_hab:a≠b)
    (hs:∀ x y,A x y=A y x) (_hl:∀ x,A x x=false)
    (hzero:∀ x∈U\({a,b}:Finset (Fin n)),(nbr A x∩W).card=2∧
      nbr A x∩W⊆U∧(a∈nbr A x∩W∨b∈nbr A x∩W))
    (hpairNo:∀ x∈U\({a,b}:Finset (Fin n)),∀ y∈nbr A x∩W,∀ z∈nbr A x∩W,y≠z→A y z=false) :
    let U0:=U\({a,b}:Finset (Fin n))
    let X:=U0.filter (fun x=>A a x=true∧A b x=false)
    let Y:=U0.filter (fun x=>A b x=true∧A a x=false)
    ∀ x∈X,∃ y∈Y,nbr A x∩W={a,y} := by
  let U0:=U\({a,b}:Finset (Fin n))
  let X:=U0.filter (fun x=>A a x=true∧A b x=false)
  let Y:=U0.filter (fun x=>A b x=true∧A a x=false)
  change ∀ x∈X,∃ y∈Y,nbr A x∩W={a,y}
  intro x hx
  have hx0:x∈U0:=(mem_filter.mp hx).1
  have hxA:A a x=true:=(mem_filter.mp hx).2.1
  have hxB:A b x=false:=(mem_filter.mp hx).2.2
  have haN:a∈nbr A x∩W:=by simp [nbr,hs x a,hxA,hUW ha]
  have hbN:b∉nbr A x∩W:=by simp [nbr,hs x b,hxB]
  have hc:((nbr A x∩W).erase a).card=1:=by rw [card_erase_of_mem haN,(hzero x hx0).1]
  obtain ⟨y,hy⟩:=card_eq_one.mp hc
  have hyN:y∈(nbr A x∩W).erase a:=by rw [hy]; simp
  have hyne:y≠a:=(mem_erase.mp hyN).1
  have hyN':y∈nbr A x∩W:=(mem_erase.mp hyN).2
  have hyb:y≠b:=fun he=>hbN (he ▸ hyN')
  have hyU: y∈U:=(hzero x hx0).2.1 hyN'
  have hy0:y∈U0:=mem_sdiff.mpr ⟨hyU,by simp [hyne,hyb]⟩
  have hAy:A a y=false:=hpairNo x hx0 a haN y hyN' hyne.symm
  have hBy:A b y=true:=by
    rcases (hzero y hy0).2.2 with h|h
    · have hc:A y a=true:=(mem_filter.mp (mem_inter.mp h).1).2
      rw [hs y a,hAy] at hc; contradiction
    · rw [hs]; exact (mem_filter.mp (mem_inter.mp h).1).2
  have hYN:y∈Y:=mem_filter.mpr ⟨hy0,hBy,hAy⟩
  exact ⟨y,hYN,by rw [←insert_erase haN,hy]⟩
#print axioms k5_single_hub_other

theorem k5_port_bijection
    (A:Fin n→Fin n→Bool) (W U:Finset (Fin n)) (a b:Fin n)
    (ha:a∈U) (hb:b∈U) (hab:a≠b) (hUW:U⊆W)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hzero:∀ x∈U\({a,b}:Finset (Fin n)),(nbr A x∩W).card=2∧
      nbr A x∩W⊆U∧(a∈nbr A x∩W∨b∈nbr A x∩W))
    (hpairNo:∀ x∈U\({a,b}:Finset (Fin n)),∀ y∈nbr A x∩W,∀ z∈nbr A x∩W,y≠z→A y z=false) :
    let U0:=U\({a,b}:Finset (Fin n))
    let X:=U0.filter (fun x=>A a x=true∧A b x=false)
    let Y:=U0.filter (fun x=>A b x=true∧A a x=false)
    X.card=Y.card := by
  let U0:=U\({a,b}:Finset (Fin n))
  let X:=U0.filter (fun x=>A a x=true∧A b x=false)
  let Y:=U0.filter (fun x=>A b x=true∧A a x=false)
  have hX:∀ x∈X,∃ y∈Y,nbr A x∩W={a,y}:=k5_single_hub_other A W U a b hUW ha hb hab hs hl hzero hpairNo
  have hzero':∀ x∈U\({b,a}:Finset (Fin n)),(nbr A x∩W).card=2∧nbr A x∩W⊆U∧(b∈nbr A x∩W∨a∈nbr A x∩W):=by
    intro x hx
    rw [pair_comm] at hx
    have hh:=hzero x hx
    exact ⟨hh.1,hh.2.1,hh.2.2.symm⟩
  have hpairNo':∀ x∈U\({b,a}:Finset (Fin n)),∀ y∈nbr A x∩W,∀ z∈nbr A x∩W,y≠z→A y z=false:=by
    intro x hx; rw [pair_comm] at hx; exact hpairNo x hx
  have hY:∀ y∈Y,∃ x∈X,nbr A y∩W={b,x}:=by
    have hh:=k5_single_hub_other A W U b a hUW hb ha hab.symm hs hl hzero' hpairNo'
    dsimp only at hh
    rw [pair_comm b a] at hh
    exact hh
  have hYsub:Y⊆W:=subset_trans (filter_subset _ _) (subset_trans sdiff_subset hUW)
  have hXsub:X⊆W:=subset_trans (filter_subset _ _) (subset_trans sdiff_subset hUW)
  have hXone:∀ x∈X,(nbr A x∩Y).card=1:=by
    intro x hx
    obtain ⟨y,hy,hxy⟩:=hX x hx
    have haY:a∉Y:=by simp [Y,U0]
    have he:nbr A x∩Y={y}:=by
      ext z
      constructor
      · intro hz
        have hh:z∈nbr A x∩W:=mem_inter.mpr ⟨(mem_inter.mp hz).1,hYsub (mem_inter.mp hz).2⟩
        rw [hxy,mem_insert] at hh
        rcases hh with he|he
        · exact (haY (he ▸ (mem_inter.mp hz).2)).elim
        · exact he
      · intro hz
        have hzy:z=y:=mem_singleton.mp hz
        subst z
        have hh:y∈nbr A x∩W:=by rw [hxy]; simp
        exact mem_inter.mpr ⟨(mem_inter.mp hh).1,hy⟩
    rw [he,card_singleton]
  have hYone:∀ y∈Y,(nbr A y∩X).card=1:=by
    intro y hy
    obtain ⟨x,hx,hxy⟩:=hY y hy
    have hbX:b∉X:=by simp [X,U0]
    have he:nbr A y∩X={x}:=by
      ext z
      constructor
      · intro hz
        have hh:z∈nbr A y∩W:=mem_inter.mpr ⟨(mem_inter.mp hz).1,hXsub (mem_inter.mp hz).2⟩
        rw [hxy,mem_insert] at hh
        rcases hh with he|he
        · exact (hbX (he ▸ (mem_inter.mp hz).2)).elim
        · exact he
      · intro hz
        have hzx:z=x:=mem_singleton.mp hz
        subst z
        have hh:x∈nbr A y∩W:=by rw [hxy]; simp
        exact mem_inter.mpr ⟨(mem_inter.mp hh).1,hx⟩
    rw [he,card_singleton]
  have hh:=crossF_count X Y hs
  rw [sum_congr rfl hXone,sum_congr rfl hYone] at hh
  simpa using hh
#print axioms k5_port_bijection
end ShapeReduction
