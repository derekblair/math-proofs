import FixedQuotient

namespace CentralReverse

variable {G X : Type*} [Group G]
variable (R : Set (FreeGroup X))

/-- If all quotient relators vanish on a lift, it defines a complement
map; Frattini non-generation rules this out for a nontrivial kernel. -/
theorem some_relator_nontrivial
    (q : G →* PresentedGroup R) (g : X → G)
    (hgen : ∀ x, q (g x) = PresentedGroup.of x)
    (hfrat : q.ker ≤ frattini G) (hn : q.ker ≠ ⊥)
    [IsCoatomic (Subgroup G)] :
    ∃ r ∈ R, FreeGroup.lift g r ≠ 1 := by
  by_contra! h
  let f := PresentedGroup.toGroup h
  have hd : q.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro a
    change q (f (PresentedGroup.of a)) = PresentedGroup.of a
    rw [PresentedGroup.toGroup.of, hgen]
  have hs : Function.RightInverse f q := fun a => DFunLike.congr_fun hd a
  have hr : f.range.map q = ⊤ := by
    apply top_unique
    intro a _
    exact ⟨f a, ⟨a,rfl⟩,hs a⟩
  have hs' : f.range ⊔ q.ker = ⊤ := by
    rw [← Subgroup.comap_map_eq q, hr, Subgroup.comap_top]
  have htop : f.range = ⊤ := frattini_nongenerating
    (top_unique (hs' ▸ sup_le_sup_left hfrat _))
  apply hn
  apply (MonoidHom.ker_eq_bot_iff q).mpr
  intro a b eq
  have hsurj := MonoidHom.range_eq_top.mp htop
  obtain ⟨x,rfl⟩ := hsurj a
  obtain ⟨y,rfl⟩ := hsurj b
  rw [hs,hs] at eq
  rw [eq]

section Presentation

variable {p : ℕ} [Fact p.Prime]

/-- Without adding a new generator, keep one relator word as a name for the
central kernel generator. -/
def reverseRelations (R : Set (FreeGroup X)) (r₀ : R)
    (c : R → ℤ) (p : ℕ) : Set (FreeGroup X) :=
  (fun r : R => r.val * (r₀.val ^ c r)⁻¹) '' {r : R | r ≠ r₀} ∪
  Set.range (fun x : X => FreeGroup.of x * r₀.val * (FreeGroup.of x)⁻¹ * r₀.val⁻¹) ∪
  {r₀.val ^ p}

theorem reverse_presentation
    (q : G →* PresentedGroup R) (g : X → G)
    (hgen : ∀ x, q (g x) = PresentedGroup.of x)
    (hcentral : q.ker ≤ Subgroup.center G)
    (hcard : Nat.card q.ker = p)
    (r₀ : R) (hz : FreeGroup.lift g r₀.val ≠ 1)
    (c : R → ℤ)
    (hvals : ∀ r : R, FreeGroup.lift g r.val = (FreeGroup.lift g r₀.val) ^ c r) :
    Nonempty (PresentedGroup (reverseRelations R r₀ c p) ≃* G) := by
  let R' := reverseRelations R r₀ c p
  let P := PresentedGroup R'
  let m := PresentedGroup.mk R'
  let z := m r₀.val
  let zg := FreeGroup.lift g r₀.val
  have he : q.comp (FreeGroup.lift g) = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro x
    change q (FreeGroup.lift g (FreeGroup.of x)) = PresentedGroup.of x
    rw [FreeGroup.lift_apply_of, hgen]
  have relker (r : R) : FreeGroup.lift g r.val ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    change (q.comp (FreeGroup.lift g)) r.val = 1
    rw [he]
    exact PresentedGroup.one_of_mem r.property
  have hzp : zg ^ p = 1 := by
    let a : q.ker := ⟨zg,relker r₀⟩
    have hd := orderOf_dvd_natCard a
    rw [hcard] at hd
    exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hrel : ∀ r ∈ R', FreeGroup.lift g r = 1 := by
    intro r hr
    rcases hr with ((⟨r,_,rfl⟩ | ⟨x,rfl⟩) | hp)
    · rw [map_mul, map_inv, map_zpow, hvals r, mul_inv_cancel]
    · have hcomm := Subgroup.mem_center_iff.mp (hcentral (relker r₀)) (g x)
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hcomm]
      group
    · have hp' : r = r₀.val ^ p := hp
      rw [hp', map_pow]
      exact hzp
  let f : P →* G := PresentedGroup.toGroup hrel
  have hm (w : FreeGroup X) : f (m w) = FreeGroup.lift g w := by
    have H : f.comp m = FreeGroup.lift g := by
      apply FreeGroup.ext_hom
      intro x
      exact (PresentedGroup.toGroup.of hrel).trans FreeGroup.lift_apply_of.symm
    exact DFunLike.congr_fun H w
  have hzP : z^p = 1 := by
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (Or.inr rfl)
  have hzc : z ∈ Subgroup.center P := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    have ha : a ∈ Subgroup.centralizer ({z} : Set P) := by
      apply PresentedGroup.generated_by
      intro x
      apply Subgroup.mem_centralizer_iff.mpr
      intro b hb
      have hb' : b = z := hb
      subst b
      have hx : m (FreeGroup.of x) * z * (m (FreeGroup.of x))⁻¹ = z := by
        have hx' := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := R')
          (x := FreeGroup.of x * r₀.val * (FreeGroup.of x)⁻¹) (y := r₀.val)
          (Or.inl (Or.inr ⟨x,rfl⟩))
        simpa only [map_mul, map_inv] using hx'
      exact (mul_inv_eq_iff_eq_mul.mp hx).symm
    exact (Subgroup.mem_centralizer_iff.mp ha z rfl).symm
  let K := Subgroup.zpowers z
  let _ : K.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzc)
  let a := QuotientGroup.mk' K
  have hk (r : R) : m r.val ∈ K := by
    by_cases hr : r = r₀
    · subst r
      exact Subgroup.mem_zpowers z
    · have he' : m r.val = z ^ c r := by
        have hx := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := R')
          (x := r.val) (y := r₀.val ^ c r)
          (Or.inl (Or.inl ⟨r,hr,rfl⟩))
        simpa only [map_zpow] using hx
      rw [he']
      exact K.zpow_mem (Subgroup.mem_zpowers z) _
  have hqrel : ∀ r ∈ R, FreeGroup.lift (fun x => a (m (FreeGroup.of x))) r = 1 := by
    intro r hr
    have hf : FreeGroup.lift (fun x => a (m (FreeGroup.of x))) r = a (m r) :=
      (FreeGroup.lift_unique (a.comp m) (fun _ => rfl)).symm
    rw [hf]
    exact (QuotientGroup.eq_one_iff _).mpr (hk ⟨r,hr⟩)
  let cover := PresentedGroup.toGroup hqrel
  have hcover : Function.Surjective cover := by
    intro u
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective K u
    rw [← hb]
    change b ∈ cover.range.comap a
    apply PresentedGroup.generated_by
    intro x
    exact ⟨PresentedGroup.of x, PresentedGroup.toGroup.of _⟩
  have hqf : (q.comp f).comp m = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro x
    change q (f (m (FreeGroup.of x))) = PresentedGroup.of x
    rw [hm, FreeGroup.lift_apply_of, hgen]
  have hK : ∀ x ∈ K, (q.comp f) x = 1 := by
    have hmz : z ∈ (q.comp f).ker := by
      apply MonoidHom.mem_ker.mpr
      change ((q.comp f).comp m) r₀.val = 1
      rw [hqf]
      exact PresentedGroup.one_of_mem r₀.property
    exact fun x hx => MonoidHom.mem_ker.mp ((Subgroup.zpowers_le.mpr hmz) hx)
  let bar := QuotientGroup.lift K (q.comp f) hK
  have hb (x : P) : bar (a x) = q (f x) := rfl
  have hid : bar.comp cover = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    change bar (cover (PresentedGroup.of x)) = PresentedGroup.of x
    rw [show cover (PresentedGroup.of x) = a (m (FreeGroup.of x)) from
      PresentedGroup.toGroup.of _, hb, hm, FreeGroup.lift_apply_of, hgen]
  have hright (x : PresentedGroup R) : bar (cover x) = x := DFunLike.congr_fun hid x
  have hbinj : Function.Injective bar := by
    intro x y eq
    obtain ⟨u,rfl⟩ := hcover x
    obtain ⟨v,rfl⟩ := hcover y
    rw [hright, hright] at eq
    rw [eq]
  have hzg : orderOf zg = p := orderOf_eq_prime hzp hz
  have hzOrder : orderOf z = p := by
    apply orderOf_eq_prime hzP
    intro h
    apply hz
    rw [← hm r₀.val]
    change f z = 1
    rw [h, map_one]
  have kernel_one (x : P) (hx : x ∈ K) (hf1 : f x = 1) : x = 1 := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hx
    have he : zg^n = 1 := by
      change (FreeGroup.lift g r₀.val)^n = 1
      rw [← hm r₀.val]
      change (f z)^n = 1
      rw [← map_zpow, hn, hf1]
    have hd := orderOf_dvd_iff_zpow_eq_one.mpr he
    rw [hzg, ← hzOrder] at hd
    exact hn.symm.trans (orderOf_dvd_iff_zpow_eq_one.mp hd)
  have hfi : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hf1 := MonoidHom.mem_ker.mp hx
    have haz : a x = 1 := by
      apply hbinj
      rw [hb, hf1, map_one, map_one]
    have hkx := (QuotientGroup.eq_one_iff x).mp haz
    exact Subgroup.mem_bot.mpr (kernel_one x hkx hf1)
  have hfs : Function.Surjective f := by
    let _ : Finite q.ker := Nat.finite_of_card_ne_zero (hcard.trans_ne (Fact.out : p.Prime).ne_zero)
    intro x
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective K (cover (q x))
    change a y = cover (q x) at hy
    have hqxy : q (f y) = q x := by rw [← hb,hy,hright]
    have hxe : x * (f y)⁻¹ ∈ q.ker := by
      apply MonoidHom.mem_ker.mpr
      simp [hqxy]
    let w : q.ker := ⟨x*(f y)⁻¹,hxe⟩
    have hwt : w ∈ Subgroup.zpowers (⟨zg,relker r₀⟩ : q.ker) := by
      have htop : Subgroup.zpowers (⟨zg,relker r₀⟩ : q.ker) = ⊤ := by
        apply (Subgroup.card_eq_iff_eq_top _).mp
        rw [Nat.card_zpowers, ← orderOf_injective q.ker.subtype Subtype.val_injective, hcard]
        exact hzg
      rw [htop]
      exact Subgroup.mem_top _
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hwt
    have hval : f (z^n) = x * (f y)⁻¹ := by
      rw [map_zpow, hm r₀.val]
      exact congrArg Subtype.val hn
    refine ⟨z^n * y, ?_⟩
    rw [map_mul, hval]
    group
  exact ⟨MulEquiv.ofBijective f ⟨hfi,hfs⟩⟩

omit [Fact p.Prime] in
theorem reverseRelations_card [Finite X] [Finite R] (r₀ : R) (c : R → ℤ) :
    (reverseRelations R r₀ c p).Finite ∧
      (reverseRelations R r₀ c p).ncard ≤ Nat.card R + Nat.card X := by
  let U : Set R := {r | r ≠ r₀}
  let a : R → FreeGroup X := fun r => r.val * (r₀.val ^ c r)⁻¹
  let b : X → FreeGroup X := fun x => FreeGroup.of x * r₀.val * (FreeGroup.of x)⁻¹ * r₀.val⁻¹
  have hU : U.ncard + 1 = Nat.card R := by
    have he : U = Set.univ \ {r₀} := by ext; simp [U]
    rw [he, Set.ncard_sdiff_singleton_add_one (Set.mem_univ r₀), Set.ncard_univ]
  have ha : (a '' U).ncard ≤ U.ncard := Set.ncard_image_le U.toFinite
  have hb : (Set.range b).ncard ≤ Nat.card X := by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ
  have hf : (a '' U ∪ Set.range b ∪ {r₀.val ^ p}).Finite :=
    ((U.toFinite.image a).union (Set.finite_range b)).union (Set.finite_singleton _)
  refine ⟨hf, ?_⟩
  change (a '' U ∪ Set.range b ∪ {r₀.val ^ p}).ncard ≤ _
  have h1 := Set.ncard_union_le (a '' U) (Set.range b)
  have h2 := Set.ncard_union_le (a '' U ∪ Set.range b) {r₀.val ^ p}
  rw [Set.ncard_singleton] at h2
  omega

/-- A central cyclic prime-order Frattini reverse step preserves the
generator set and increases the relator count by at most its size. -/
theorem reverse_step [Finite G] [Finite X] [Finite R]
    (q : G →* PresentedGroup R) (g : X → G)
    (hgen : ∀ x, q (g x) = PresentedGroup.of x)
    (hfrat : q.ker ≤ frattini G) (hcentral : q.ker ≤ Subgroup.center G)
    (hcard : Nat.card q.ker = p) :
    ∃ R' : Set (FreeGroup X), R'.Finite ∧ R'.ncard ≤ Nat.card R + Nat.card X ∧
      Nonempty (PresentedGroup R' ≃* G) := by
  classical
  have hn : q.ker ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hcard
    have hp := (Fact.out : p.Prime).one_lt
    omega
  obtain ⟨r,hr,hnz⟩ := some_relator_nontrivial R q g hgen hfrat hn
  let r₀ : R := ⟨r,hr⟩
  have he : q.comp (FreeGroup.lift g) = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro x
    change q (FreeGroup.lift g (FreeGroup.of x)) = PresentedGroup.of x
    rw [FreeGroup.lift_apply_of, hgen]
  let zg (r : R) : q.ker := ⟨FreeGroup.lift g r.val, by
    apply MonoidHom.mem_ker.mpr
    change (q.comp (FreeGroup.lift g)) r.val = 1
    rw [he]
    exact PresentedGroup.one_of_mem r.property⟩
  have hord : orderOf (zg r₀) = p := by
    apply orderOf_eq_prime
    · exact orderOf_dvd_iff_pow_eq_one.mp (hcard ▸ orderOf_dvd_natCard (zg r₀))
    · exact fun eq => hnz (congrArg Subtype.val eq)
  have htop : Subgroup.zpowers (zg r₀) = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, hord, hcard]
  have hpow (t : R) : ∃ c : ℤ, (zg r₀) ^ c = zg t :=
    Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top (zg t))
  choose c hc using hpow
  have hvals (t : R) : FreeGroup.lift g t.val = (FreeGroup.lift g r₀.val) ^ c t :=
    congrArg Subtype.val (hc t).symm
  obtain ⟨hfin,hc'⟩ := reverseRelations_card (p := p) R r₀ c
  exact ⟨reverseRelations R r₀ c p, hfin, hc',
    reverse_presentation R q g hgen hcentral hcard r₀ hnz c hvals⟩

theorem reverse_step_surjective [Finite G] [Finite X] [Finite R]
    (q : G →* PresentedGroup R) (hq : Function.Surjective q)
    (hfrat : q.ker ≤ frattini G) (hcentral : q.ker ≤ Subgroup.center G)
    (hcard : Nat.card q.ker = p) :
    ∃ R' : Set (FreeGroup X), R'.Finite ∧ R'.ncard ≤ Nat.card R + Nat.card X ∧
      Nonempty (PresentedGroup R' ≃* G) := by
  classical
  choose g hg using fun x : X => hq (PresentedGroup.of x)
  exact reverse_step R q g hg hfrat hcentral hcard

end Presentation

end CentralReverse
