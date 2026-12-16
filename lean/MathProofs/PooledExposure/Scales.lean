import MathProofs.PooledExposure.Square

/-!
# Counting exceptional scales

The minimal-polynomial condition gives a deterministic choice. This separate
count also applies to extensions of lower degree and bounds the fraction
of nonzero scales that fail any square determinant test.
-/

noncomputable section
namespace PooledExposure
open Polynomial Finset
open scoped Classical

variable {J E : Type} [Fintype J] [Field E] {p : Plan J} {B : ℕ}

abbrev Full (p : Plan J) (B : ℕ) :=
  {A : Roster p // Capped p A ∧ size p A = words p B}

def positions (T : Full p B) : Row (counts T.val) ≃ Fin (words p B) :=
  Fintype.equivFinOfCardEq (by
    unfold Row
    rw [Fintype.card_sigma]
    refine Eq.trans ?_ T.property.2
    exact sum_congr rfl fun j _ => Fintype.card_fin (counts T.val j))

variable (F : Type) [Field F] [Algebra E F]

theorem bad_scales (β : J → E) (α : Shares p E) (hβ : Function.Injective β)
    (hα : ∀ j, Function.Injective (α j)) (hn : ∀ j i, α j i ≠ 0) (D : ℕ)
    (hd : ∀ e : J → ℕ, (∀ j, e j ≤ p.k j) → ∑ j, e j = words p B → width e p.k ≤ D) :
    ∃ bad : Finset F, bad.card ≤ Fintype.card (Full p B) * D ∧
      ∀ x : F, x ≠ 0 → x ∉ bad → ∀ T : Full p B,
        ((system (positions T) β (view T.val α)).scaled p.k (algebraMap E F) x).det ≠ 0 := by
  let g := fun T : Full p B => system (positions T) β (view T.val α)
  let Q := fun T => (g T).reduced p.k
  let Z := fun T => ((Q T).map (algebraMap E F)).roots.toFinset
  have bound (T : Full p B) : (Z T).card ≤ D := by
    have hl := (g T).degree_bound (k := p.k) T.property.1
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots_map_le_natDegree (f := algebraMap E F) (Q T)).trans
      (hl.trans (hd _ T.property.1 T.property.2)))
  refine ⟨univ.biUnion Z, ?_, ?_⟩
  · simpa only [card_univ] using card_biUnion_le_card_mul univ Z D (fun T _ => bound T)
  intro x hx hbad T
  have hk : ∀ j, counts T.val j ≤ p.k j := T.property.1
  have hq : Q T ≠ 0 := by
    intro h
    have hz (j : J) : Function.Injective fun i => view T.val α ⟨j,i⟩ :=
      (hα j).comp (Subtype.val_injective.comp (index T.val j).injective)
    apply truncated_det (positions T) β (view T.val α) hβ hz (fun _ => hn _ _) hk
    rw [← (g T).constant hk]
    unfold Q at h
    rw [h, eval_zero]
  rw [Rows.factor _ hk]
  refine mul_ne_zero (pow_ne_zero _ hx) fun he => hbad ?_
  apply mem_biUnion.mpr
  refine ⟨T, mem_univ _, ?_⟩
  have hr : x ∈ (Q T).rootSet F := (mem_rootSet_of_ne hq).mpr (by rw [aeval_def]; exact he)
  rw [rootSet_def] at hr
  exact hr

end PooledExposure
