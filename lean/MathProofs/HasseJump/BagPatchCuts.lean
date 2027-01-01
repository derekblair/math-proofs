import MathProofs.HasseJump.BagPatchNet

/-! # Generating terminal sets without a powerset of the graph

A trial can use the leaves directly. Surplus sets, including those
from overlapping or empty terminal sets, cannot force acceptance.
-/

namespace HasseJump.Frontier.Detour.Patch
open Finset

variable {n : ℕ}

def options (n : ℕ) : ℕ → Finset (Area n)
  | 0 => {∅}
  | r+1 =>
    let F := options n r
    F ∪ (univ : Area n).biUnion fun v => F.image (insert v)

theorem options_card (n r : ℕ) : (options n r).card ≤ (n+1)^r := by
  induction r with
  | zero => simp [options]
  | succ r ih =>
    rw [options]
    refine (card_union_le _ _).trans ?_
    have le := card_biUnion_le_card_mul (univ : Area n)
      (fun v => (options n r).image (insert v)) ((n+1)^r)
      (fun _ _ => card_image_le.trans ih)
    rw [card_univ,Fintype.card_fin] at le
    exact (Nat.add_le_add ih le).trans_eq (by rw [pow_succ]; ring)

variable {G : Fin n → Fin n → Bool} {U S : Area n} {k r d : ℕ}

theorem option_mem (sz : S.card ≤ r) : S ∈ options n r := by
  induction r generalizing S with
  | zero =>
    have eq : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero sz)
    simp [options,eq]
  | succ r ih =>
    rw [options]
    rcases S.eq_empty_or_nonempty with eq | ⟨v,m⟩
    · exact mem_union_left _ (ih (S := S) (by simp [eq]))
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,
      mem_image.mpr ⟨S.erase v,ih (S := S.erase v) (by have := card_erase_add_one m; omega),insert_erase m⟩⟩)

def proposals (G : Fin n → Fin n → Bool) (k r d : ℕ) (U : Area n) :=
  (options n r).biUnion fun C => (options n r).biUnion fun D =>
    leaves (induced G U) C D k (2*d+1)

def cap (n k r d : ℕ) := (n+1)^r * ((n+1)^r * (2*d+1)^k)

theorem proposals_card (G : Fin n → Fin n → Bool) (k r d : ℕ) (U : Area n) :
    (proposals G k r d U).card ≤ cap n k r d := by
  have count := options_card n r
  unfold proposals cap
  refine (card_biUnion_le_card_mul _ _ ((n+1)^r * (2*d+1)^k) ?_).trans
    (Nat.mul_le_mul_right _ count)
  intro C _
  refine (card_biUnion_le_card_mul _ _ ((2*d+1)^k) ?_).trans
    (Nat.mul_le_mul_right _ count)
  intro D _
  simpa only [max_eq_right (show 1 ≤ 2*d+1 by omega)] using
    leaves_card (induced G U) C D k (2*d+1)

/-- Only a pair of full components witnessing this cut is needed. -/
def Local (G : Fin n → Fin n → Bool) (U S : Area n) (r d : ℕ) :=
  ∃ a ∈ U \ S, ∃ b ∈ U \ S, a ≠ b ∧ ¬ Link G (U \ S) a b ∧
    (∀ x ∈ S, Link G (U \ S) a x ∧ Link G (U \ S) b x) ∧
    Packed (induced G U) (sideOf G U S a) S r d ∧
    Packed (induced G U) (sideOf G U S b) S r d

theorem proposal_mem (sym : ∀ u v, G u v = G v u) (sub : S ⊆ U) (sz : S.card ≤ k)
    (ok : Local G U S r d) : S ∈ proposals G k r d U := by
  obtain ⟨a,ma,b,mb,diff,no,full,left,right⟩ := ok
  have sy := induced_sym (U := U) sym
  obtain ⟨C,sc,lc⟩ := left.cover sy (last_contact ma sub (fun x m => (full x m).1))
  obtain ⟨D,sd,rd⟩ := right.cover sy (last_contact mb sub (fun x m => (full x m).2))
  have off (v) : Disjoint (sideOf G U S v) S :=
    disjoint_left.mpr fun _ m => (mem_sdiff.mp (mem_sideOf.mp m).1).2
  refine mem_biUnion.mpr ⟨C,option_mem sc,mem_biUnion.mpr ⟨D,option_mem sd,
    leaves_complete ?_ (lc.restores rd sy (off a) (off b)) sz⟩⟩
  intro x mx y my
  have ax := lc.inside mx
  have by' := rd.inside my
  exact (prefix_separates (mem_sdiff.mp (mem_sideOf.mp ax).1).1
    (mem_sdiff.mp (mem_sideOf.mp by').1).1).mpr (side_pair sym diff no ax by').2

/-- At zero radius one centre per chosen contact suffices. This
fallback does not require any cycle or distance theorem. -/
theorem local_wide (m : Minimal G U S) (d : ℕ) : Local G U S n d := by
  obtain ⟨_,a,ma,b,mb,diff,no,full⟩ := m
  have bound (v) : Packed (induced G U) (sideOf G U S v) S n d := by
    intro C _ _
    exact (card_le_univ C).trans_eq (Fintype.card_fin n)
  exact ⟨a,ma,b,mb,diff,no,full,bound a,bound b⟩

end HasseJump.Frontier.Detour.Patch
