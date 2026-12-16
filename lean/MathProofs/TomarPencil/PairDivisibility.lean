import MathProofs.TomarPencil.CyclicTargets

/-! A partition preserves divisibility on any subset of its objects.
This gives a test both for the initial target set and for the targets
left after fixing the spreads through the common marked block. -/
namespace TomarPencil
open Finset

namespace ExactCover
variable {α : Type*} [DecidableEq α] {pool : Finset (Finset α)} {B : Finset α}
  {mask : Finset α → ℕ} {pivot : Pivot α} {n : ℕ}

def Divisible (pool : Finset (Finset α)) (B : Finset α) : Prop :=
  ∀ M : Finset α, ∀ k : ℕ, (∀ A ∈ pool, A ⊆ B → k ∣ (A ∩ M).card) → k ∣ (B ∩ M).card

theorem divisible (h : (solve pool mask pivot n B).Nonempty) : Divisible pool B := by
  obtain ⟨m,i⟩ := h
  have p := pick pivot i
  clear i
  intro M k
  induction p with
  | stop => simp
  | @take d A U v r s _ ih =>
    intro step
    have e : (U \ A) ∩ M = (U ∩ M) \ (A ∩ M) := by
      ext
      simp only [mem_sdiff,mem_inter]
      tauto
    have le : A ∩ M ⊆ U ∩ M := inter_subset_inter s (Subset.refl _)
    have a := ih (fun C c u => step C c (u.trans sdiff_subset))
    rw [e,card_sdiff_of_subset le] at a
    have b := dvd_add a (step _ r s)
    rwa [Nat.sub_add_cancel (card_le_card le)] at b

end ExactCover

namespace TD.Skeleton
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton}

theorem divisible_of_not_rejected (h : ¬ S.Rejected) :
    ExactCover.Divisible S.pool S.targets := by
  classical
  let pivot : ExactCover.Pivot (L × L) := fun _ v => ⟨v.choose,v.choose_spec⟩
  exact ExactCover.divisible (nonempty_iff_ne_empty.mpr
    (show S.search pivot ≠ ∅ from fun e => h ⟨pivot,e⟩))

/-- A nine-row set with all internal pairs still required gives 72
ordered pairs. Contributions of zero or 30 cannot partition them. -/
theorem reject_nine {D : Finset L} (nine : D.card = 9) (target : pairsOf D ⊆ S.targets)
    (sizes : ∀ R ∈ S.candidates, (S.complete R ∩ D).card ≤ 1 ∨ (S.complete R ∩ D).card = 6) :
    S.Rejected := by
  by_contra h
  have k : 30 ∣ (S.targets ∩ pairsOf D).card := by
    apply divisible_of_not_rejected h
    intro A i _
    obtain ⟨R,r,rfl⟩ := mem_image.mp i
    have e : pairsOf (S.complete R) ∩ pairsOf D = pairsOf (S.complete R ∩ D) := by
      ext ⟨l,m⟩
      simp only [mem_inter,pair_iff]
      tauto
    rw [e]
    have c := pairs_count (S.complete R ∩ D)
    rcases sizes R r with a|a
    · rcases (show (S.complete R ∩ D).card = 0 ∨ (S.complete R ∩ D).card = 1 by omega)
        with b|b <;> rw [b] at c <;> omega
    rw [a] at c
    omega
  rw [inter_eq_right.mpr target] at k
  have b := pairs_count D
  rw [nine] at b
  omega

end TD.Skeleton
end TomarPencil
