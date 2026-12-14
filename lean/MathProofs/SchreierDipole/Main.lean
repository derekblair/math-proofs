import MathProofs.SchreierDipole.OrderTwo
import MathProofs.SchreierDipole.SlitRoot
import MathProofs.SchreierDipole.Seven
import MathProofs.SchreierDipole.OneRoot
import MathProofs.SchreierDipole.Cyclic
import MathProofs.SchreierDipole.RailRoot
import MathProofs.SchreierDipole.Odd
import MathProofs.SchreierDipole.Two
import MathProofs.SchreierDipole.Cases
import MathProofs.SchreierDipole.StripRoots

/-! The finite-index theorem. The reduction and its last two-row
case are stated separately, then composed in `headline`. -/
namespace SchreierDipole

universe u
variable {G : Type u} [Group G] (H : Subgroup G) (x y : G)

/-- The full statement, on the actual right cosets in the question. -/
def Headline : Prop :=
  ∀ (G : Type u) [Group G] [IsMulCommutative (commutator G)] (H : Subgroup G)
    [Finite (Coset H)] (x y : G), Subgroup.closure ({x,y} : Set G) = ⊤ →
      Proper H x y → Dyadic (Edge H x y)

def Outstanding (L : AddSubgroup Site) : Prop :=
  Strip.Exact L (1,0,2)

/-- It suffices to consider the order-two marking.
Only odd, nontrivial derived actions without a smaller arm contraction are needed. -/
def Residual : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsMulCommutative (commutator G)]
    (H : Subgroup G) (x y : G), Subgroup.closure ({x,y} : Set G) = ⊤ →
      Proper H x y → ¬2 ∣ Nat.card (commutator G) → ¬commutator G ≤ H → ¬Contractible H x y →
      Outstanding (periods H x y) → Dyadic (Edge H x y)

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
    have descend (s t : G) (hc : Contractible H s t) : Dyadic (Edge H s t) := by
      obtain ⟨K,a,b,k,hk,hg,lt,⟨p⟩⟩ := hc
      rw [size] at lt
      have := subgroup_meta K
      apply compress _ a b (fun _ _ => edge_symm H s t) hk p
      exact fun hp => ih _ lt K _ a b rfl hg hp (subgroup_odd K odd)
    by_cases h : Flat.free (periods H x y) 3
    · exact (Strip.free_three H x y h).dyadic
    apply Palette.reduce gen proper h
    intro s t hg hp form
    apply Strip.classify hg hp form
    intro a b ha hb split
    by_cases hc : Contractible H a b
    · exact descend a b hc
    rcases split.resolve_left hc with long | sm
    · rcases Strip.narrow H a b long with done | more
      · exact done.dyadic
      · exact Strip.remaining H a b Strip.roots hb more
    · rcases Strip.small H a b Strip.roots sm with done | last
      · exact done
      · rcases Strip.drop_one last with one | more
        · exact One.one_site H a b One.Data.solved ha hb odd one
        · obtain ⟨m,hm,exactness⟩ := more
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl|rfl|rfl|rfl
          · exact rest G H a b ha hb odd ab hc exactness
          · exact Rail.klein Rail.n0 ha odd ab exactness
          · exact Rail.cyclic Rail.n0 ha odd ab exactness
          · exact Double.seven ha odd ab exactness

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

/-- The two-row calculation discharges the restricted statement. -/
theorem residual : Residual.{u} := by
  intro G _ _ _ H x y gen proper odd ab _ m
  exact Slit.order_two Slit.solved gen proper odd ab m

/-- Every proper finite-index metabelian Schreier dipole has a simple
cycle of length a power of two, with exponent at least two. -/
theorem headline : Headline.{u} := headline_iff.mpr residual

theorem dyadic_of_metabelian [Finite (Coset H)] [IsMulCommutative (commutator G)]
    (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (proper : Proper H x y) :
    Dyadic (Edge H x y) := headline G H x y gen proper

end SchreierDipole
