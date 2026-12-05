import FixedQuotient

namespace SolublePresentation
open Subgroup

variable {X G : Type*} [Group G]

def yWord : FreeGroup (X ⊕ Unit) := FreeGroup.of (Sum.inr ())

def extensionRels (R : Set (FreeGroup X)) (p : ℕ) (w : FreeGroup X)
    (c : X → FreeGroup X) : Set (FreeGroup (X ⊕ Unit)) :=
  FreeGroup.map Sum.inl '' R ∪ Set.range (fun x : X =>
    yWord * FreeGroup.of (Sum.inl x) * yWord⁻¹ * (FreeGroup.map Sum.inl (c x))⁻¹) ∪
  {yWord^p * (FreeGroup.map Sum.inl w)⁻¹}

/-- Extend a finite presented normal subgroup by one cyclic quotient generator and
at most one new relation per old generator plus one power relation. -/
theorem extend
    (K : Subgroup G) [K.Normal] [Finite K] (R : Set (FreeGroup X))
    (e : PresentedGroup R ≃* K) {p : ℕ} [Fact p.Prime]
    (hp : Nat.card (G ⧸ K) = p) :
    ∃ (w : FreeGroup X) (c : X → FreeGroup X),
      Nonempty (PresentedGroup (extensionRels R p w c) ≃* G) := by
  classical
  let q := QuotientGroup.mk' K
  let _ : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero (hp.trans_ne (Fact.out : p.Prime).ne_zero)
  have hp1 := (Fact.out : p.Prime).one_lt
  have hnt : Nontrivial (G ⧸ K) := Finite.one_lt_card_iff_nontrivial.mp (hp ▸ hp1)
  obtain ⟨a,ha⟩ := exists_ne (1 : G ⧸ K)
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective K a
  change q y = a at hy
  have hya : q y ≠ 1 := hy.trans_ne ha
  have hpow : (q y)^p=1 := orderOf_dvd_iff_pow_eq_one.mp (hp ▸ orderOf_dvd_natCard (q y))
  let kpow : K := ⟨y^p, (QuotientGroup.eq_one_iff _).mp ((map_pow q _ _).trans hpow)⟩
  let kcon (x : X) : K :=
    ⟨y * (e (PresentedGroup.of x) : G) * y⁻¹, ‹K.Normal›.conj_mem _ (e _).property _⟩
  have words (k : K) : ∃ u : FreeGroup X, e (PresentedGroup.mk R u) = k :=
    (e.surjective.comp (PresentedGroup.mk_surjective R)) k
  obtain ⟨w,hw⟩ := words kpow
  choose c hc using fun x => words (kcon x)
  refine ⟨w,c,?_⟩
  let T := extensionRels R p w c
  let P := PresentedGroup T
  let mk := PresentedGroup.mk T
  let Y : P := mk yWord
  let g : X ⊕ Unit → G := Sum.elim (fun x => e (PresentedGroup.of x)) (fun _ => y)
  have hl : (FreeGroup.lift g).comp (FreeGroup.map Sum.inl) =
      K.subtype.comp (e.toMonoidHom.comp (PresentedGroup.mk R)) := by
    apply FreeGroup.ext_hom
    intro x
    simp [g]
    rfl
  have hl' (u : FreeGroup X) : FreeGroup.lift g (FreeGroup.map Sum.inl u) =
      (e (PresentedGroup.mk R u) : G) := DFunLike.congr_fun hl u
  have hgy : FreeGroup.lift g yWord = y := FreeGroup.lift_apply_of
  have hrels : ∀ u ∈ T, FreeGroup.lift g u = 1 := by
    intro u hu
    rcases hu with ((⟨r,hr,rfl⟩ | ⟨x,rfl⟩) | hu)
    · rw [hl', PresentedGroup.one_of_mem hr, map_one]
      rfl
    · simp only [map_mul, map_inv, hgy, FreeGroup.lift_apply_of, hl', hc, g,
        Sum.elim_inl, kcon]
      exact mul_inv_cancel _
    · have e : u = yWord^p * (FreeGroup.map Sum.inl w)⁻¹ := hu
      rw [e, map_mul, map_pow, hgy, map_inv, hl', hw]
      exact mul_inv_cancel _
  let f : P →* G := PresentedGroup.toGroup hrels
  have fm : f.comp mk = FreeGroup.lift g := by
    apply FreeGroup.ext_hom
    intro x
    exact (PresentedGroup.toGroup.of hrels).trans FreeGroup.lift_apply_of.symm
  have fy : f Y = y := (DFunLike.congr_fun fm yWord).trans hgy
  have jr : ∀ r ∈ R, FreeGroup.lift (fun x => mk (FreeGroup.of (Sum.inl x))) r = 1 := by
    intro r hr
    have hm : FreeGroup.lift (fun x => mk (FreeGroup.of (Sum.inl x))) =
        mk.comp (FreeGroup.map Sum.inl) := by
      apply FreeGroup.ext_hom
      intro x
      simp
    rw [hm]
    exact PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨r,hr,rfl⟩))
  let j : PresentedGroup R →* P := PresentedGroup.toGroup jr
  have jmk (r : FreeGroup X) : j (PresentedGroup.mk R r) = mk (FreeGroup.map Sum.inl r) := by
    have H : j.comp (PresentedGroup.mk R) = mk.comp (FreeGroup.map Sum.inl) := by
      apply FreeGroup.ext_hom
      intro x
      exact (PresentedGroup.toGroup.of jr).trans (by simp)
    exact DFunLike.congr_fun H r
  have fj (x : PresentedGroup R) : f (j x) = (e x : G) := by
    obtain ⟨r,rfl⟩ := PresentedGroup.mk_surjective R x
    rw [jmk]
    exact (DFunLike.congr_fun fm _).trans (hl' r)
  have jinj : Function.Injective j := by
    intro x x' h
    apply e.injective
    apply Subtype.ext
    simpa only [fj] using congrArg f h
  let L := j.range
  let _ : Finite (PresentedGroup R) := Finite.of_equiv _ e.toEquiv.symm
  let _ : Finite L := Finite.of_equiv _ (MonoidHom.ofInjective jinj).toEquiv
  have ycon (x : X) : Y * j (PresentedGroup.of x) * Y⁻¹ = j (PresentedGroup.mk R (c x)) := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := T)
      (x := yWord * FreeGroup.of (Sum.inl x) * yWord⁻¹)
      (y := FreeGroup.map Sum.inl (c x)) (Or.inl (Or.inr ⟨x,rfl⟩))
    rw [jmk, show j (PresentedGroup.of x) = mk (FreeGroup.of (Sum.inl x)) from
      PresentedGroup.toGroup.of jr]
    simpa only [map_mul,map_inv] using h
  have yL : ∀ u ∈ L, (MulAut.conj Y) u ∈ L := by
    rintro u ⟨v,rfl⟩
    change v ∈ L.comap ((MulAut.conj Y).toMonoidHom.comp j)
    apply PresentedGroup.generated_by
    intro x
    change Y * j (PresentedGroup.of x) * Y⁻¹ ∈ L
    rw [ycon]
    exact ⟨_,rfl⟩
  have ynorm : Y ∈ Subgroup.normalizer (L : Set P) := by
    apply Subgroup.mem_normalizer_iff.mpr
    let cL : L → L := fun u => ⟨(MulAut.conj Y) u.val,yL u.val u.property⟩
    have cS : Function.Surjective cL := Finite.surjective_of_injective (by
      intro a b h
      exact Subtype.ext ((MulAut.conj Y).injective (congrArg Subtype.val h)))
    intro u
    constructor
    · exact yL u
    · intro hu
      obtain ⟨v,hv⟩ := cS ⟨_,hu⟩
      have he := (MulAut.conj Y).injective (congrArg Subtype.val hv)
      exact he ▸ v.property
  have hnL : L.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    apply top_unique
    intro u _
    apply PresentedGroup.generated_by
    rintro (x | ⟨⟩)
    · exact Subgroup.le_normalizer ⟨PresentedGroup.of x, PresentedGroup.toGroup.of jr⟩
    · exact ynorm
  let _ : L.Normal := hnL
  let q' := QuotientGroup.mk' L
  have htop : Subgroup.zpowers (q' Y) = ⊤ := by
    apply top_unique
    intro u _
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective L u
    change v ∈ (Subgroup.zpowers (q' Y)).comap q'
    apply PresentedGroup.generated_by
    rintro (x | ⟨⟩)
    · have hx : mk (FreeGroup.of (Sum.inl x)) ∈ L :=
        ⟨PresentedGroup.of x,PresentedGroup.toGroup.of jr⟩
      change q' (mk (FreeGroup.of (Sum.inl x))) ∈ Subgroup.zpowers (q' Y)
      have hz : q' (mk (FreeGroup.of (Sum.inl x))) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      rw [hz]
      exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  have hYp : (q' Y)^p = 1 := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := T)
      (x := yWord^p) (y := FreeGroup.map Sum.inl w) (Or.inr rfl)
    change Y^p = mk (FreeGroup.map Sum.inl w) at *
    rw [← map_pow, h, ← jmk]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  have hqc : Nat.card (P ⧸ L) ≤ p := by
    rw [← Subgroup.card_top, ← htop, Nat.card_zpowers]
    exact Nat.le_of_dvd (Fact.out : p.Prime).pos (orderOf_dvd_iff_pow_eq_one.mpr hYp)
  let qbar : P ⧸ L →* G ⧸ K := QuotientGroup.lift L (q.comp f) (by
    rintro u ⟨v,rfl⟩
    change q (f (j v)) = 1
    rw [fj]
    exact (QuotientGroup.eq_one_iff _).mpr (e v).property)
  have hb (u : P) : qbar (q' u) = q (f u) := rfl
  have hbY : qbar (q' Y) = q y := (hb _).trans (congrArg q fy)
  have hbs : Function.Surjective qbar := by
    intro u
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card hp (g' := u) hya)
    exact ⟨(q' Y)^k, by rw [map_zpow,hbY,hk]⟩
  have hFinQ : Finite (P ⧸ L) := by
    have hne : Nat.card (P ⧸ L) ≠ 0 := by
      rw [← Subgroup.card_top, ← htop, Nat.card_zpowers]
      exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,(Fact.out : p.Prime).pos,hYp⟩).orderOf_pos.ne'
    exact Nat.finite_of_card_ne_zero hne
  let _ := hFinQ
  have hbc : Nat.card (P ⧸ L) = Nat.card (G ⧸ K) := by
    apply le_antisymm (hp.symm ▸ hqc)
    exact Nat.card_le_card_of_surjective _ hbs
  have hbi := (Nat.bijective_iff_surjective_and_card _).mpr ⟨hbs,hbc⟩
  have hfi : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp (le_antisymm ?_ bot_le)
    intro u hu
    have huv : f u=1 := MonoidHom.mem_ker.mp hu
    have hqv : q' u = 1 := hbi.1 (by rw [hb,huv,map_one,map_one])
    obtain ⟨v,rfl⟩ := (QuotientGroup.eq_one_iff _).mp hqv
    have hv : v=1 := e.injective (Subtype.ext (by rw [← fj,huv,map_one]; rfl))
    rw [hv,map_one]
    exact Subgroup.one_mem _
  have hfs : Function.Surjective f := by
    intro u
    obtain ⟨v,hv⟩ := hbs (q u)
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective L v
    have hqu : q (f x) = q u := (hb x).symm.trans ((congrArg qbar hx).trans hv)
    have hk : u * (f x)⁻¹ ∈ K := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (u * (f x)⁻¹) = 1
      simp [hqu]
    obtain ⟨z,hz⟩ := e.surjective ⟨_,hk⟩
    refine ⟨j z*x,?_⟩
    rw [map_mul,fj,hz]
    change u*(f x)⁻¹*f x = u
    group
  exact ⟨MulEquiv.ofBijective f ⟨hfi,hfs⟩⟩


theorem extensionRels_card [Finite X] (R : Set (FreeGroup X)) (hR : R.Finite)
    (p : ℕ) (w : FreeGroup X) (c : X → FreeGroup X) :
    (extensionRels R p w c).Finite ∧
      (extensionRels R p w c).ncard ≤ R.ncard + Nat.card X + 1 := by
  let A : Set (FreeGroup (X ⊕ Unit)) := FreeGroup.map Sum.inl '' R
  let b (x : X) : FreeGroup (X ⊕ Unit) :=
    yWord * FreeGroup.of (Sum.inl x) * yWord⁻¹ * (FreeGroup.map Sum.inl (c x))⁻¹
  let C : Set (FreeGroup (X ⊕ Unit)) := {yWord^p * (FreeGroup.map Sum.inl w)⁻¹}
  have hb : (Set.range b).ncard ≤ Nat.card X := by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ
  refine ⟨((hR.image _).union (Set.finite_range _)).union (Set.finite_singleton _),?_⟩
  change (A ∪ Set.range b ∪ C).ncard ≤ _
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_image_le hR) hb))
    (by simp [C]))

theorem exists_prime_quotient [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ (K : Subgroup G) (hK : K.Normal), letI := hK; (Nat.card (G ⧸ K)).Prime := by
  have hc := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := G)
  obtain ⟨M,hM,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (Abelianization G))).resolve_left (by
    intro he
    have h1 := congrArg (Subgroup.comap (Abelianization.of (G := G))) he
    rw [MonoidHom.comap_bot, Abelianization.ker_of, Subgroup.comap_top] at h1
    exact hc.ne h1)
  let f := (QuotientGroup.mk' M).comp (Abelianization.of (G := G))
  have hs : Function.Surjective f :=
    (QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective (commutator G))
  refine ⟨f.ker,inferInstance,?_⟩
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv
  rw [he]
  exact CommGroup.is_simple_iff_prime_card.mp (CommGroup.isSimpleGroup_iff_isCoatom.mpr hM)

theorem empty_presentation [Subsingleton G] :
    Nonempty (PresentedGroup (∅ : Set (FreeGroup Empty)) ≃* G) := by
  let f : PresentedGroup (∅ : Set (FreeGroup Empty)) →* G :=
    PresentedGroup.toGroup (f := Empty.elim) (by simp)
  have h : ∀ x : PresentedGroup (∅ : Set (FreeGroup Empty)), x = 1 := by
    intro x
    apply Subgroup.mem_bot.mp
    apply PresentedGroup.generated_by
    intro j
    exact j.elim
  exact ⟨MulEquiv.ofBijective f ⟨fun _ _ _ => (h _).trans (h _).symm,
    fun x => ⟨1,Subsingleton.elim _ _⟩⟩⟩

universe u

/-- Over any finite solvable group, the number of prime factors of its order,
with multiplicities, gives a generator bound and a triangular relator bound. -/
theorem bounded_soluble (l : ℕ) {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
    (hl : (Nat.card G).primeFactorsList.length = l) :
    ∃ (X : Type) (R : Set (FreeGroup X)), Finite X ∧ Nat.card X = l ∧ R.Finite ∧
      R.ncard ≤ l*(l+1)/2 ∧ Nonempty (PresentedGroup R ≃* G) := by
  induction l generalizing G with
  | zero =>
    have hc0 : (Nat.card G).primeFactorsList = [] := List.length_eq_zero_iff.mp hl
    have hc := ((Nat.primeFactorsList_eq_nil _).mp hc0).resolve_left Nat.card_pos.ne'
    let _ : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨Empty,∅,inferInstance,by simp,Set.finite_empty,by simp,empty_presentation⟩
  | succ l ih =>
    have hs : Nontrivial G := by
      by_contra! hh
      let _ : Subsingleton G := hh
      rw [Nat.card_unique, (Nat.primeFactorsList_eq_nil 1).mpr (Or.inr rfl)] at hl
      simp at hl
    obtain ⟨K,hK,hp⟩ := exists_prime_quotient (G := G)
    let _ : K.Normal := hK
    let p := Nat.card (G ⧸ K)
    let _ : Fact p.Prime := ⟨hp⟩
    have hmul : Nat.card G = p * Nat.card K := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have hkl : (Nat.card K).primeFactorsList.length = l := by
      have hh := (Nat.perm_primeFactorsList_mul hp.ne_zero
        (Nat.card_pos.ne' : Nat.card K ≠ 0)).length_eq
      rw [← hmul, hl, Nat.primeFactorsList_prime hp, List.length_append] at hh
      simp at hh
      omega
    obtain ⟨X,R,hf,hX,hR,hRc,⟨e⟩⟩ := ih hkl
    obtain ⟨w,c,hiso⟩ := extend K R e rfl
    obtain ⟨hRf,hRn⟩ := extensionRels_card R hR p w c
    refine ⟨X ⊕ Unit, extensionRels R p w c, inferInstance,?_,hRf,?_,hiso⟩
    · rw [Nat.card_sum,hX]
      simp
    · apply hRn.trans
      rw [hX]
      have h : (l+1)*(l+1+1) = l*(l+1)+2*(l+1) := by ring
      omega


theorem fixed_soluble_quotient_count
    {I N Q : Type*} [Group N] [Finite N] [Group Q] [Finite Q] [Group.IsSolvable Q]
    (G : I → Type*) [∀ i, Group (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (exactness : ∀ i, ∃ q : G i →* Q, Function.Surjective q ∧ Nonempty (N ≃* q.ker)) :
    let l := (Nat.card Q).primeFactorsList.length
    Finite I ∧ Nat.card I ≤ Nat.card (N ≃* N)^l * Nat.card N^(l*(l+1)/2) := by
  classical
  let l := (Nat.card Q).primeFactorsList.length
  obtain ⟨X,R,hX,hXc,hR,hRc,⟨eq⟩⟩ := bounded_soluble l (G := Q) rfl
  let _ : Finite R := hR.to_subtype
  have count (i : I) : ∃ d : (X → N ≃* N) × (R → N),
      ∃ (im : N →* G i) (g : X → G i) (q : G i →* PresentedGroup R),
      Function.Injective im ∧ q.ker = im.range ∧
      (∀ x, q (g x) = PresentedGroup.of x) ∧
      (∀ x n, g x * im n * (g x)⁻¹ = im (d.1 x n)) ∧
      (∀ r : R, FreeGroup.lift g r.val = im (d.2 r)) := by
    obtain ⟨q,hqs,⟨en⟩⟩ := exactness i
    let q' := eq.symm.toMonoidHom.comp q
    have hs : Function.Surjective q' := eq.symm.surjective.comp hqs
    have hker : q'.ker = q.ker := MonoidHom.ker_comp_of_injective _ _ eq.symm.injective
    let im := q.ker.subtype.comp en.toMonoidHom
    have imj : Function.Injective im := Subtype.val_injective.comp en.injective
    have hrange : q'.ker = im.range := by
      rw [hker]
      ext k
      constructor
      · intro hk
        obtain ⟨u,hu⟩ := en.surjective ⟨k,hk⟩
        exact ⟨u,congrArg Subtype.val hu⟩
      · rintro ⟨u,rfl⟩
        exact (en u).property
    choose g hg using fun x : X => hs (PresentedGroup.of x)
    have he : q'.comp (FreeGroup.lift g) = PresentedGroup.mk R := by
      apply FreeGroup.ext_hom
      intro x
      rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hg]
      rfl
    have hr (r : R) : FreeGroup.lift g r.val ∈ q.ker := by
      rw [← hker]
      apply MonoidHom.mem_ker.mpr
      change (q'.comp (FreeGroup.lift g)) r.val = 1
      rw [he]
      exact PresentedGroup.one_of_mem r.property
    let a (x : X) : N ≃* N := (en.trans (MulAut.conjNormal (H := q.ker) (g x))).trans en.symm
    let v (r : R) := en.symm ⟨FreeGroup.lift g r.val,hr r⟩
    refine ⟨(a,v),im,g,q',imj,hrange,hg,?_,?_⟩
    · intro x n
      change _ = ((en (en.symm ((MulAut.conjNormal (H := q.ker) (g x)) (en n)))) : G i)
      rw [en.apply_symm_apply]
      rfl
    · intro r
      change _ = ((en (en.symm ⟨FreeGroup.lift g r.val,hr r⟩)) : G i)
      rw [en.apply_symm_apply]
  choose data hdata using count
  have di : Function.Injective data := by
    intro i j h
    apply different
    obtain ⟨u,g,q,hi,hk,hq,ha,hr⟩ := hdata i
    obtain ⟨u',g',q',hi',hk',hq',ha',hr'⟩ := hdata j
    exact ⟨(FixedQuotient.realizationIso R (data i).1 (data i).2 u g q hi hk hq ha hr).symm.trans
      (FixedQuotient.realizationIso R (data i).1 (data i).2 u' g' q' hi' hk' hq'
        (h.symm ▸ ha') (h.symm ▸ hr'))⟩
  have ub := Nat.card_le_card_of_injective _ di
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,hXc,Nat.card_coe_set_eq] at ub
  have hn : 0 < Nat.card N := Nat.card_pos
  exact ⟨Finite.of_injective _ di,ub.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hRc))⟩

end SolublePresentation
