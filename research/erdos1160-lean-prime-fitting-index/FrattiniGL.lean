import FrattiniAutKernel

namespace FrattiniGL

private noncomputable def addEquivLinearEquiv {M : Type*} [AddCommGroup M]
    (p : ℕ) [Module (ZMod p) M] : (M ≃+ M) ≃ (M ≃ₗ[ZMod p] M) where
  toFun a := LinearEquiv.ofBijective (a.toAddMonoidHom.toZModLinearMap p) a.bijective
  invFun a := a.toAddEquiv
  left_inv := by intro a; ext x; rfl
  right_inv := by intro a; ext x; rfl

theorem quotient_aut_card {G : Type*} [Group G] [Finite G] {p s : ℕ}
    [pp : Fact p.Prime] (hp : IsPGroup p G)
    (hs : Nat.card (G ⧸ frattini G) = p^s) :
    Nat.card (MulAut (G ⧸ frattini G)) =
      ∏ i : Fin s, (p^s - p^(i : ℕ)) := by
  classical
  let C := G ⧸ frattini G
  let _ : CommGroup C := FrattiniRank.quotientCommGroup hp
  let M := Additive C
  let _ : Module (ZMod p) M := FrattiniRank.quotientZMod hp
  let _ : Finite C := inferInstanceAs (Finite (G ⧸ frattini G))
  let _ : Finite M := inferInstanceAs (Finite C)
  let _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let n := Module.finrank (ZMod p) M
  let b := Module.finBasis (ZMod p) M
  have hd : Nat.card C = p^n := by
    change Nat.card M = p^n
    calc
      Nat.card M = Nat.card (Fin n → ZMod p) := Nat.card_congr b.equivFun.toEquiv
      _ = p^n := by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  have hn : n = s := Nat.pow_right_injective pp.out.two_le (hd.symm.trans hs)
  have hsize : Nat.card (MulAut C) = ∏ i : Fin n, (p^n - p^(i : ℕ)) := by
    calc
      Nat.card (MulAut C) = Nat.card (M ≃ₗ[ZMod p] M) :=
        Nat.card_congr (MulEquiv.toAdditive.trans (addEquivLinearEquiv p))
      _ = Nat.card (GL (Fin n) (ZMod p)) :=
        Nat.card_congr ((Matrix.GeneralLinearGroup.toLin' b).trans
          (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) M)).symm.toEquiv
      _ = ∏ i : Fin n, (p^n - p^(i : ℕ)) := by rw [Matrix.card_GL_field, ZMod.card]
  exact hsize.trans (congrArg (fun d => ∏ i : Fin d, (p^d - p^(i : ℕ))) hn)

theorem aut_dvd_gl_product {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp : IsPGroup p G) :
    ∃ s h : ℕ, Nat.card G = p^h ∧ Nat.card (G ⧸ frattini G) = p^s ∧
      Nat.card (MulAut G) ∣ p^(s*(h-s)) * (∏ i : Fin s, (p^s - p^(i : ℕ))) := by
  obtain ⟨s,h,hh,hs,hd⟩ := FrattiniAutKernel.automorphism_group_dvd hp
  rw [quotient_aut_card hp hs] at hd
  exact ⟨s,h,hh,hs,hd⟩

/-- The finite normal-subgroup step used for a self-centralizing Fitting
subgroup. The self-centralizing hypothesis is explicit. -/
theorem quotient_card_dvd_aut_of_self_centralizing
    {G : Type*} [Group G] [Finite G] (F : Subgroup G) [F.Normal]
    (hc : Subgroup.centralizer (F : Set G) ≤ F) :
    Nat.card (G ⧸ F) ∣ Nat.card (MulAut F) := by
  let act : G →* MulAut F := MulAut.conjNormal
  have hc' : act.ker ≤ Subgroup.centralizer (F : Set G) := by
    intro g hg
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have h := congrArg (fun e : MulAut F => (e ⟨a,ha⟩ : G)) (MonoidHom.mem_ker.mp hg)
    change g * a * g⁻¹ = a at h
    have h' := congrArg (fun b => b*g) h
    simpa [mul_assoc, eq_comm] using h'
  have hindex : F.index ∣ act.ker.index :=
    ⟨act.ker.relIndex F, by
      rw [mul_comm, Subgroup.relIndex_mul_index (hc'.trans hc)]⟩
  rw [← Subgroup.index_eq_card]
  apply hindex.trans
  rw [Subgroup.index_ker]
  exact (Subgroup.card_dvd_of_le (le_top : act.range ≤ ⊤)).trans
    (by rw [Subgroup.card_top])

/-- Automorphisms restrict injectively to a generating family of
characteristic factors, with no need to assume the factors disjoint. -/
theorem aut_dvd_characteristic_product {G I : Type*} [Group G] [Fintype I]
    (H : I → Subgroup G) [∀ i, (H i).Characteristic]
    (hgen : (⨆ i, H i) = ⊤) :
    Nat.card (MulAut G) ∣ ∏ i, Nat.card (MulAut (H i)) := by
  let f := MonoidHom.pi (fun i => MulAut.characteristic (H i))
  have hf : Function.Injective f := by
    intro a b hab
    apply MulEquiv.ext
    intro g
    let E := MonoidHom.eqLocus a.toMonoidHom b.toMonoidHom
    have hE : (⨆ i, H i) ≤ E := by
      apply iSup_le
      intro i x hx
      have hx' := congrArg (fun k => (k i ⟨x,hx⟩ : G)) hab
      exact hx'
    exact hE (hgen.symm ▸ Subgroup.mem_top g)
  have he : Nat.card (MulAut G) = Nat.card f.range :=
    Nat.card_congr (Equiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)
  rw [he, ← Nat.card_pi]
  exact (Subgroup.card_dvd_of_le (le_top : f.range ≤ ⊤)).trans
    (by rw [Subgroup.card_top])

/-- Exact structural Fitting test conditional only on self-centralizing and
a specified characteristic p-group factorization. -/
theorem quotient_dvd_factor_gl {G I : Type*} [Group G] [Finite G] [Fintype I]
    (F : Subgroup G) [F.Normal] (hc : Subgroup.centralizer (F : Set G) ≤ F)
    (H : I → Subgroup F) [∀ i, (H i).Characteristic]
    (hgen : (⨆ i, H i) = ⊤)
    (p h s : I → ℕ)
    (prime : ∀ i, (p i).Prime)
    (hcard : ∀ i, Nat.card (H i) = (p i)^(h i))
    (hphi : ∀ i, Nat.card ((H i) ⧸ frattini (H i)) = (p i)^(s i)) :
    Nat.card (G ⧸ F) ∣ ∏ i,
      (p i)^((s i)*(h i-s i)) * (∏ j : Fin (s i), ((p i)^(s i) - (p i)^(j : ℕ))) := by
  apply (quotient_card_dvd_aut_of_self_centralizing F hc).trans
  apply (aut_dvd_characteristic_product H hgen).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  let _ : Fact ((p i).Prime) := ⟨prime i⟩
  have hg : IsPGroup (p i) (H i) := IsPGroup.of_card (hcard i)
  obtain ⟨s',h',hh,hs,hd⟩ := aut_dvd_gl_product hg
  have heh : h' = h i := Nat.pow_right_injective (prime i).two_le (hh.symm.trans (hcard i))
  have hes : s' = s i := Nat.pow_right_injective (prime i).two_le (hs.symm.trans (hphi i))
  subst h'
  subst s'
  exact hd

/-- For a finite nilpotent self-centralizing normal subgroup, the factors
are the actual characteristic Sylow subgroups, not supplied as data. -/
theorem nilpotent_quotient_divisibility {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) [F.Normal] (hc : Subgroup.centralizer (F : Set G) ≤ F)
    (hNil : Group.IsNilpotent F)
    (P : ∀ i : ((Nat.card F).primeFactors : Type), Sylow (i : ℕ) F) :
    ∃ h s : ((Nat.card F).primeFactors : Type) → ℕ,
      (∀ i, Nat.card (P i : Subgroup F) = (i : ℕ)^(h i)) ∧
      (∀ i, Nat.card ((P i : Subgroup F) ⧸ frattini (P i : Subgroup F)) = (i : ℕ)^(s i)) ∧
      Nat.card (G ⧸ F) ∣ ∏ i : ((Nat.card F).primeFactors : Type),
        (i : ℕ)^((s i)*(h i-s i)) *
          (∏ j : Fin (s i), ((i : ℕ)^(s i) - (i : ℕ)^(j : ℕ))) := by
  classical
  let I := ((Nat.card F).primeFactors : Type)
  let p : I → ℕ := fun i => i.val
  have prime (i : I) : (p i).Prime := (Nat.mem_primeFactors.mp i.property).1
  let H (i : I) : Subgroup F := P i
  have hNormal : ∀ (q : ℕ) (_hq : Fact q.Prime) (S : Sylow q F), (S : Subgroup F).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := F)).out 1 4).mp hNil
  let _ : ∀ i, (H i).Characteristic := fun i =>
    let _ : Fact (p i).Prime := ⟨prime i⟩
    (P i).characteristic_of_normal (hNormal (p i) inferInstance (P i))
  have hg : (⨆ i, H i) = ⊤ := by
    apply Subgroup.index_eq_one.mp
    by_contra hn
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
    have hqF : q ∣ Nat.card F := hd.trans (Subgroup.index_dvd_card _)
    let i : I := ⟨q, Nat.mem_primeFactors.mpr ⟨hq,hqF,Nat.card_pos.ne'⟩⟩
    let _ : Fact (p i).Prime := ⟨prime i⟩
    exact (P i).not_dvd_index (hd.trans (Subgroup.index_dvd_of_le (le_iSup H i)))
  have hh (i : I) : ∃ h s : ℕ,
      Nat.card (H i) = (p i)^h ∧ Nat.card ((H i) ⧸ frattini (H i)) = (p i)^s := by
    let _ : Fact (p i).Prime := ⟨prime i⟩
    obtain ⟨h,hh⟩ := (P i).isPGroup'.exists_card_eq
    obtain ⟨s,hs,_,_⟩ := FrattiniRank.frattini_rank_card (P i).isPGroup'
    exact ⟨h,s,hh,hs⟩
  choose h s hcard hphi using hh
  exact ⟨h,s,hcard,hphi,quotient_dvd_factor_gl F hc H hg p h s prime hcard hphi⟩

end FrattiniGL
