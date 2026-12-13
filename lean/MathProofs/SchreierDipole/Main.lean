import MathProofs.SchreierDipole.Odd
import MathProofs.SchreierDipole.Two
import MathProofs.SchreierDipole.Radius

/-! Precise remaining cases of the finite-index theorem. The
equivalence below leaves the restricted assertion open. -/
namespace SchreierDipole

universe u
variable {G : Type u} [Group G] (H : Subgroup G) (x y : G)

/-- The full statement, on the actual right cosets in the question. -/
def Headline : Prop :=
  ∀ (G : Type u) [Group G] [IsMulCommutative (commutator G)] (H : Subgroup G)
    [Finite (Coset H)] (x y : G), Subgroup.closure ({x,y} : Set G) = ⊤ →
      Proper H x y → Dyadic (Edge H x y)

/-- There are eighteen possible nonzero displacements up to sign.
Only odd, nontrivial derived actions without a smaller arm contraction are needed. -/
def Residual : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsMulCommutative (commutator G)]
    (H : Subgroup G) (x y : G), Subgroup.closure ({x,y} : Set G) = ⊤ →
      Proper H x y → ¬2 ∣ Nat.card (commutator G) → ¬commutator G ≤ H → ¬Contractible H x y →
      (∃ d : Site, d ≠ 0 ∧ Flat.radius d ≤ 3 ∧ d ∈ periods H x y) → Dyadic (Edge H x y)

theorem odd_case (rest : Residual.{u}) (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [IsMulCommutative (commutator G)]
      (H : Subgroup G) (x y : G), Nat.card (Coset H) = n →
      Subgroup.closure ({x,y} : Set G) = ⊤ → Proper H x y →
      ¬2 ∣ Nat.card (commutator G) → Dyadic (Edge H x y) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ H x y size gen proper odd
    by_cases ab : commutator G ≤ H
    · exact abelian_case H x y ab proper
    by_cases hc : Contractible H x y
    · obtain ⟨K,a,b,k,hk,hg,lt,⟨p⟩⟩ := hc
      rw [size] at lt
      have := subgroup_meta K
      apply compress _ a b (fun _ _ => edge_symm H x y) hk p
      exact fun hp => ih _ lt K _ a b rfl hg hp (subgroup_odd K odd)
    by_cases h : Flat.free (periods H x y) 3
    · exact (Radius.dichotomy H x y h).resolve_right hc
    apply rest G H x y gen proper odd ab hc
    unfold Flat.free at h
    push Not at h
    obtain ⟨d, hd, hm, hn⟩ := h
    exact ⟨d, hn, hm, hd⟩

/-- In the finite case first project through the 2-primary derived subgroup,
then divide it out. A projected parallel pair is handled by the lift itself. -/
theorem finite_case [Finite G] [IsMulCommutative (commutator G)]
    (rest : Residual.{u}) (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (proper : Proper H x y) : Dyadic (Edge H x y) := by
  apply lift_normal_two H (primary G) x y (primary_two G) proper
  intro h
  let f := QuotientGroup.mk' (primary G)
  have onto := QuotientGroup.mk'_surjective (primary G)
  have ker : f.ker ≤ H ⊔ primary G := by
    rw [show f.ker = primary G from QuotientGroup.ker_mk' _]
    exact le_sup_right
  have := meta_image f onto
  exact pullback _ f onto ker (odd_case rest _ _ _ _ _ rfl (generated_image f onto gen)
    (proper_image _ f onto ker h) (derived_odd G))

/-- The inverse in the right permutation representation makes this a
homomorphism. Its kernel is contained in the original stabilizer. -/
theorem finite_image [Finite (Coset H)] [IsMulCommutative (commutator G)]
    (rest : Residual.{u}) (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (proper : Proper H x y) : Dyadic (Edge H x y) := by
  let f := (Transfer.MetabelianSchreier.permRep H).rangeRestrict
  have onto : Function.Surjective f := MonoidHom.rangeRestrict_surjective _
  have ker : f.ker ≤ H := by
    intro a ha
    have e := congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    have e' := DFunLike.congr_fun e (coset H 1)
    change coset H (1 * a⁻¹) = coset H 1 at e'
    simpa using (coset_eq H _ _).mp e'
  have := meta_image f onto
  exact pullback H f onto ker (finite_case _ _ _ rest (generated_image f onto gen)
    (proper_image _ f onto ker proper))

theorem headline_iff : Headline.{u} ↔ Residual.{u} := by
  constructor
  · intro h G _ _ _ H x y gen proper _ _ _ _
    exact h G H x y gen proper
  · intro h G _ _ H _ x y gen proper
    exact finite_image H x y h gen proper

end SchreierDipole
