import FrattiniRank
import CentralReverse

open scoped commutatorElement

namespace RankedPresentation

variable (p d : ℕ)

private def orderedWord (i j : Fin d) : FreeGroup (Fin d) :=
  if i = j then FreeGroup.of i ^ p else ⁅FreeGroup.of i, FreeGroup.of j⁆

private def baseWord : Sym2 (Fin d) → FreeGroup (Fin d) :=
  Sym2.lift ⟨fun i j => orderedWord p d (min i j) (max i j),
    fun i j => by simp only [min_comm i j, max_comm i j]⟩

def baseRelations : Set (FreeGroup (Fin d)) := Set.range (baseWord p d)

theorem baseRelations_card :
    (baseRelations p d).Finite ∧ (baseRelations p d).ncard ≤ d*(d+1)/2 := by
  refine ⟨Set.finite_range _, ?_⟩
  calc
    (baseRelations p d).ncard ≤ Nat.card (Sym2 (Fin d)) := by
      rw [baseRelations, ← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le Set.finite_univ
    _ = d*(d+1)/2 := by
      rw [Sym2.natCard, Nat.card_fin, Nat.choose_two_right]
      simp [Nat.mul_comm]

local notation "B" => PresentedGroup (baseRelations p d)
local notation "m" => PresentedGroup.mk (baseRelations p d)

private theorem gpow (i : Fin d) : (m (FreeGroup.of i))^p = 1 := by
  rw [← map_pow]
  have h : baseWord p d (Sym2.mk i i) = FreeGroup.of i ^ p := by
    simp [baseWord, orderedWord]
  exact PresentedGroup.one_of_mem ⟨_,h⟩

private theorem gcomm (i j : Fin d) :
    m (FreeGroup.of i) * m (FreeGroup.of j) = m (FreeGroup.of j) * m (FreeGroup.of i) := by
  by_cases h : i = j
  · subst j; rfl
  rcases lt_or_gt_of_ne h with h₁ | h₁
  · have he : baseWord p d (Sym2.mk i j) = ⁅FreeGroup.of i, FreeGroup.of j⁆ := by
      simp [baseWord, orderedWord, min_eq_left h₁.le, max_eq_right h₁.le, h]
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact PresentedGroup.one_of_mem ⟨_,he⟩
  · have he : baseWord p d (Sym2.mk i j) = ⁅FreeGroup.of j, FreeGroup.of i⁆ := by
      simp [baseWord, orderedWord, min_eq_right h₁.le, max_eq_left h₁.le, h]
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact PresentedGroup.one_of_mem ⟨_,he⟩

@[instance_reducible] def baseComm : CommGroup B :=
  CommGroup.mk (fun x y => by
    have hgen (i : Fin d) : (PresentedGroup.of i : B) ∈ Subgroup.center B := by
      apply Subgroup.mem_center_iff.mpr
      intro a
      have ha : a ∈ Subgroup.centralizer ({PresentedGroup.of i} : Set B) := by
        apply PresentedGroup.generated_by
        intro j
        apply Subgroup.mem_centralizer_iff.mpr
        intro b hb
        have he : b = PresentedGroup.of i := hb
        rw [he]
        exact gcomm p d i j
      exact (Subgroup.mem_centralizer_iff.mp ha _ rfl).symm
    have hy : y ∈ Subgroup.center B := PresentedGroup.generated_by _ _ hgen y
    exact Subgroup.mem_center_iff.mp hy x)

theorem base_pow (x : B) : x^p = 1 := by
  let _ : CommGroup B := baseComm p d
  let H : Subgroup B :=
    { carrier := {x | x^p = 1}
      one_mem' := one_pow p
      mul_mem' := by intro x y hx hy; change (x*y)^p = 1; rw [mul_pow, hx,hy,mul_one]
      inv_mem' := by intro x hx; change x⁻¹ ^ p = 1; rw [inv_pow,hx,inv_one] }
  exact PresentedGroup.generated_by _ H (gpow p d) x

@[instance_reducible] def baseModule :
    letI := baseComm p d
    Module (ZMod p) (Additive B) := by
  letI := baseComm p d
  exact AddCommGroup.zmodModule (fun x => base_pow p d x.toMul)

theorem elementary_presentation :
    Nonempty (B ≃* Multiplicative (Fin d → ZMod p)) := by
  classical
  let V := Fin d → ZMod p
  let b := Pi.basisFun (ZMod p) (Fin d)
  let fg : Fin d → Multiplicative V := fun i => Multiplicative.ofAdd (b i)
  have hr : ∀ r ∈ baseRelations p d, FreeGroup.lift fg r = 1 := by
    rintro _ ⟨r,rfl⟩
    induction r using Sym2.ind with
    | h i j =>
      simp only [baseWord, Sym2.lift_mk]
      unfold orderedWord
      split
      · rw [map_pow, FreeGroup.lift_apply_of]
        change p • (b (min i j) : V) = 0
        ext k
        simp
      · rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  let f : B →* Multiplicative V := PresentedGroup.toGroup hr
  let _ : CommGroup B := baseComm p d
  let _ : Module (ZMod p) (Additive B) := baseModule p d
  let bg : Fin d → Additive B := fun i => Additive.ofMul (PresentedGroup.of i)
  let l : V →ₗ[ZMod p] (Additive B) := b.constr (ZMod p) bg
  let g : Multiplicative V →* B := AddMonoidHom.toMultiplicative l.toAddMonoidHom
  have hl (i : Fin d) : l (b i) = bg i := b.constr_basis (ZMod p) bg i
  have hgf : g.comp f = MonoidHom.id B := by
    apply PresentedGroup.ext
    intro i
    change g (f (PresentedGroup.of i)) = PresentedGroup.of i
    rw [PresentedGroup.toGroup.of hr]
    exact congrArg Additive.toMul (hl i)
  let fA : Additive B →+ V :=
    { toFun := fun x => (f x.toMul).toAdd
      map_zero' := f.map_one
      map_add' := f.map_mul }
  let L := fA.toZModLinearMap p
  have hfg : L.comp l = LinearMap.id := by
    apply b.ext
    intro i
    change L (l (b i)) = b i
    rw [hl]
    exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of hr)
  have hsur : Function.Surjective f := by
    intro x
    refine ⟨g x, ?_⟩
    exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hfg x.toAdd)
  have hinj : Function.Injective f := by
    intro x y h
    have he := congrArg g h
    change (g.comp f) x = (g.comp f) y at he
    rw [hgf] at he
    exact he
  exact ⟨MulEquiv.ofBijective f ⟨hinj,hsur⟩⟩

private theorem frattini_vector {G : Type*} [Group G] [Finite G] [pp : Fact p.Prime]
    (hp : IsPGroup p G) (hc : Nat.card (G ⧸ frattini G) = p^d) :
    Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod p)) := by
  classical
  let C := G ⧸ frattini G
  let _ : CommGroup C := FrattiniRank.quotientCommGroup hp
  let M := Additive C
  let _ : Module (ZMod p) M := FrattiniRank.quotientZMod hp
  let _ : Finite C := inferInstanceAs (Finite (G ⧸ frattini G))
  let _ : Finite M := inferInstanceAs (Finite C)
  let _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let s := Module.finrank (ZMod p) M
  let b := Module.finBasis (ZMod p) M
  have hn : Nat.card C = p^s := by
    change Nat.card M = p^s
    calc
      Nat.card M = Nat.card (Fin s → ZMod p) := Nat.card_congr b.equivFun.toEquiv
      _ = p^s := by rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]
  have he : s = d := Nat.pow_right_injective pp.out.two_le (hn.symm.trans hc)
  subst d
  exact ⟨AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv⟩

/-- Rank-d finite p-groups admit a presentation on d generators with at most
d(d+1)/2+d(a-d) relators, where their order is p^a. -/
theorem bounded_presentation [pp : Fact p.Prime] (a : ℕ)
    {G : Type*} [Group G] [Finite G] (hc : Nat.card G = p^a)
    (hgen : ∃ g : Fin d → G, Subgroup.closure (Set.range g) = ⊤)
    (hmin : ∀ k, (∃ g : Fin k → G, Subgroup.closure (Set.range g) = ⊤) → d ≤ k) :
    d ≤ a ∧ ∃ R : Set (FreeGroup (Fin d)), R.Finite ∧
      R.ncard ≤ d*(d+1)/2 + d*(a-d) ∧ Nonempty (PresentedGroup R ≃* G) := by
  induction a generalizing G with
  | zero =>
    have hsub : Subsingleton G := by
      rw [pow_zero] at hc
      exact Finite.card_le_one_iff_subsingleton.mp hc.le
    have hzero : ∃ g : Fin 0 → G, Subgroup.closure (Set.range g) = ⊤ :=
      ⟨Fin.elim0, Subsingleton.elim _ _⟩
    have hd : d = 0 := Nat.eq_zero_of_le_zero (hmin 0 hzero)
    subst d
    have hR := baseRelations_card p 0
    obtain ⟨e⟩ := elementary_presentation p 0
    let _ := hsub
    have ev : Multiplicative (Fin 0 → ZMod p) ≃* G :=
      MulEquiv.ofBijective (1 : Multiplicative (Fin 0 → ZMod p) →* G)
        ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun g => ⟨1, Subsingleton.elim _ _⟩⟩
    exact ⟨le_rfl,baseRelations p 0,hR.1,by simpa using hR.2,⟨e.trans ev⟩⟩
  | succ a ih =>
    have hp : IsPGroup p G := IsPGroup.of_card hc
    by_cases hφ : frattini G = ⊥
    · obtain ⟨s,hs,hgs,hms⟩ := FrattiniRank.frattini_rank_card hp
      have hsd : s = d := le_antisymm (hms d hgen) (hmin s hgs)
      subst s
      let e : (G ⧸ frattini G) ≃* G :=
        (QuotientGroup.quotientMulEquivOfEq hφ).trans QuotientGroup.quotientBot
      have hda : d = a+1 := Nat.pow_right_injective pp.out.two_le
        ((hs.symm.trans (Nat.card_congr e.toEquiv)).trans hc)
      obtain ⟨e'⟩ := frattini_vector p d hp hs
      obtain ⟨e''⟩ := elementary_presentation p d
      have hr := baseRelations_card p d
      exact ⟨hda.le,baseRelations p d,hr.1,hr.2.trans (Nat.le_add_right _ _),
        ⟨e''.trans (e'.symm.trans e)⟩⟩
    · obtain ⟨C,hCn,hCφ,hCz,hCp,hCa,hRank⟩ :=
        CentralFrattini.central_frattini_step hp hφ
      let _ : C.Normal := hCn
      have hc' : Nat.card (G ⧸ C) = p^a := by
        apply Nat.mul_left_cancel pp.out.pos
        rw [hCa, hc, pow_succ, mul_comm]
      obtain ⟨hda,R,hRf,hRc,⟨er⟩⟩ := ih hc' ((hRank d).mp hgen)
        (fun k hk => hmin k ((hRank k).mpr hk))
      let _ : Finite R := hRf.to_subtype
      let q := er.symm.toMonoidHom.comp (QuotientGroup.mk' C)
      have hq : Function.Surjective q := er.symm.surjective.comp (QuotientGroup.mk'_surjective C)
      have hqk : q.ker = C := by
        rw [MonoidHom.ker_comp_of_injective _ _ er.symm.injective, QuotientGroup.ker_mk']
      obtain ⟨R',hRf',hRc',hIso⟩ := CentralReverse.reverse_step_surjective R q hq
        (hqk.symm ▸ hCφ) (hqk.symm ▸ hCz) (hqk.symm ▸ hCp)
      rw [Nat.card_fin, Nat.card_coe_set_eq] at hRc'
      refine ⟨hda.trans (Nat.le_succ _),R',hRf',hRc'.trans ?_,hIso⟩
      have he : a+1-d = (a-d)+1 := by omega
      calc
        R.ncard + d ≤ (d*(d+1)/2 + d*(a-d)) + d := Nat.add_le_add_right hRc d
        _ = d*(d+1)/2 + d*(a+1-d) := by simp only [he, Nat.mul_succ, add_assoc]

end RankedPresentation
