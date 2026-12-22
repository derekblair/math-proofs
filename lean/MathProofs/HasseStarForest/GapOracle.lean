import MathProofs.HasseStarForest.GapPartition
import MathProofs.HasseStarForest.WindowOracle

namespace HasseStarForest.GapPartition
open AnchorPartition OracleResidue BucketOrder WindowOracle Finset
noncomputable section
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A] (a : A ↪ X)
local notation "I" => Fin (Fintype.card A + Fintype.card A + 1)

/-- Forget all comparisons internal to a gap. -/
@[instance_reducible] def skeleton (b : X → I) : PartialOrder X where
  le x y := x = y ∨ b x < b y
  le_refl _ := .inl rfl
  le_trans x y z h k := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact .inr h
    exact .inr (h.trans k)
  le_antisymm x y h k := by
    rcases h with h | h
    · exact h
    rcases k with k | k
    · exact k.symm
    exact (h.asymm k).elim

theorem between (f : Label X) (x y : X) (hx : x ∉ Set.range a) (hy : y ∉ Set.range a)
    (h : profile a f x < profile a f y) :
    ∃ i, profile a f x < profile a f (a i) ∧ profile a f (a i) < profile a f y := by
  by_contra! bad
  have hsub : through a f y ⊆ before a f x := by
    intro i hi
    have l := (mem_filter.mp hi).2.lt_of_ne (fun e => hy ⟨i, f.injective e⟩)
    refine mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun e => ?_⟩
    have u := e.lt_of_ne (fun he => hx ⟨i, f.injective he.symm⟩)
    exact (bad i (strict a f u (.inr ⟨i,rfl⟩))).not_gt (strict a f l (.inl ⟨i,rfl⟩))
  have sub (z : X) : before a f z ⊆ through a f z :=
    monotone_filter_right _ fun _ _ e => e.le
  exact h.not_ge (Fin.le_def.mpr (Nat.add_le_add
    (card_le_card ((sub y).trans hsub)) (card_le_card (hsub.trans (sub x)))))

theorem covered (f : Label X) :
    letI := skeleton (profile a f)
    ∀ x y, x ⋖ y → x ∈ Set.range a ∨ y ∈ Set.range a := by
  let := skeleton (profile a f)
  have lt (x y : X) : x < y ↔ profile a f x < profile a f y := by
    rw [lt_iff_le_not_ge]
    change ((x = y ∨ profile a f x < profile a f y) ∧ ¬ (y = x ∨ profile a f y < profile a f x)) ↔ _
    constructor
    · rintro ⟨rfl | h, hn⟩
      · exact (hn (.inl rfl)).elim
      · exact h
    intro h
    refine ⟨.inr h, ?_⟩
    rintro (rfl | k)
    · exact lt_irrefl _ h
    · exact h.asymm k
  intro x y h
  by_contra! hn
  obtain ⟨i, l, u⟩ := between a f x y hn.1 hn.2 ((lt _ _).mp h.1)
  exact h.2 ((lt _ _).mpr l) ((lt _ _).mpr u)

def queries (b : X → I) :=
  letI := skeleton b
  ∑ g : Label A, if valid a g then Nat.card (LinearExtensions (Query a) (rel a g)) else 0

theorem queries_eq (f : Label X) :
    queries a (profile a f) = Nat.card (Global (profile a f) (fun _ _ => False)) := by
  let := skeleton (profile a f)
  -- The empty relation gives unconstrained permutations inside each block.
  unfold queries
  rw [← count_oracles a (covered a f)]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  constructor
  · intro h
    refine ⟨fun x y e => (h x y (.inr e)).lt_of_ne ?_, fun _ _ e => e.elim⟩
    intro he
    exact e.ne (congrArg (profile a f) (g.injective he))
  · rintro ⟨h, _⟩ x y (rfl | e)
    · exact le_rfl
    · exact (h x y e).le

theorem free_count (Y : Type) [Fintype Y] :
    Nat.card (LinearExtensions Y (fun _ _ => False)) = (Fintype.card Y).factorial := by
  let e : LinearExtensions Y (fun _ _ => False) ≃ Label Y :=
    ⟨Subtype.val, fun f => ⟨f, fun _ _ h => h.elim⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact Fintype.card_equiv (Fintype.equivFin Y)

theorem normalization (b : X → I) (hb : ∃ f, profile a f = b) :
    queries a b = ∏ i, (Fintype.card (Block b i)).factorial := by
  obtain ⟨f, rfl⟩ := hb
  rw [queries_eq, BucketOrder.count _ _ (fun _ _ h => h.elim)]
  exact prod_congr rfl fun _ _ => free_count _

variable [PartialOrder X]

/-- Only original residual covers are tested within each block. -/
theorem weighted :
    Nat.card (LinearExtensions X (· ≤ ·)) =
      ∑ b : Profiles a (· ⋖ ·), queries a b.val *
        (∏ i, Nat.card (LinearExtensions (Block b.val i)
          (fun x y => residual a x.val y.val))) /
        (∏ i, (Fintype.card (Block b.val i)).factorial) := by
  let : LocallyFiniteOrder X := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  have hc : Nat.card (LinearExtensions X (· ≤ ·)) = Nat.card (LinearExtensions X (· ⋖ ·)) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro f
    exact ⟨fun h x y e => h x y e.le, fun h _ _ e => (monotone_iff_forall_covBy f).mpr h e⟩
  rw [hc, count a (· ⋖ ·)]
  refine sum_congr ?_ ?_
  · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  intro b _
  rw [normalization a b.val b.property.1, Nat.mul_div_cancel_left _ (prod_pos fun i _ =>
    Nat.factorial_pos _)]
  refine prod_congr rfl ?_
  intro i _
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  refine ⟨fun h x y e => h x y e.1, fun h x y e => h x y ⟨e, ?_, ?_⟩⟩
  all_goals
    intro ha
    obtain ⟨f, hf⟩ := b.property.1
    have eq : profile a f x.val = profile a f y.val := by rw [hf, x.property, y.property]
    have ne : f x.val ≠ f y.val := fun he => e.lt.ne (f.injective he)
    rcases lt_or_gt_of_ne ne with l | l
    · exact (strict a f l (by first | exact .inl ha | exact .inr ha)).ne eq
    · exact (strict a f l (by first | exact .inl ha | exact .inr ha)).ne eq.symm

end
end HasseStarForest.GapPartition
