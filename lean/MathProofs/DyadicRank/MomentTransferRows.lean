import MathProofs.DyadicRank.MomentLocalFilter

/-! A sender can expose three restrictions of its old row, or
the blank. Remove the original blank before counting the images. -/
noncomputable section
namespace DyadicRank.MomentTransfer
open Finset
open MomentLocal (letters)
open MomentPrune (Masks prune mem_prune keep_iff)
open MomentObstruction (alphabet)
open MomentTrace (rows)
open Route (Input)
variable {n : ℕ}

def expand (s : Masks n) (A : Finset (Finset (Fin n))) :=
  let D := A.erase ∅
  insert ∅ ((D.image fun u => u ∩ s.mid) ∪ (D.image fun u => u ∩ s.dst) ∪
    (D.image fun u => u ∩ (s.mid ∪ s.dst)))

theorem expand_bound (s : Masks n) {A : Finset (Finset (Fin n))} (h : ∅ ∈ A) :
    (expand s A).card + 2 ≤ 3*A.card := by
  have he := card_erase_of_mem h
  have hp := card_pos.mpr (show A.Nonempty from ⟨∅,h⟩)
  have hb : (expand s A).card ≤
      (A.erase ∅).card + (A.erase ∅).card + (A.erase ∅).card + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        card_image_le)))
  omega

theorem row_mem (s : Masks n) (N : Input n) (x : Fin n) (t : Finset (Fin n))
    {A : Finset (Finset (Fin n))} (h : (N x).toFinset ∩ t ∈ A) :
    (prune s N x).toFinset ∩ t ∈ expand s A := by
  let u := (N x).toFinset ∩ t
  let y := (prune s N x).toFinset ∩ t
  have hm (v : Fin n) : v ∈ y ↔ v ∈ u ∧
      (x ∈ s.src ∧ v ∈ s.mid ∨ x ∈ s.mid ∧ v ∈ s.dst) := by
    simp only [y,u,mem_inter,List.mem_toFinset,mem_prune,keep_iff]
    exact ⟨fun hv => ⟨⟨hv.1.1,hv.2⟩,hv.1.2⟩,fun hv => ⟨⟨hv.1.1,hv.2⟩,hv.1.2⟩⟩
  change y ∈ expand s A
  by_cases hu : u = ∅
  · have hy : y = ∅ := by ext v; simp [hm,hu]
    rw [hy]
    exact mem_insert_self _ _
  have hd : u ∈ A.erase ∅ := mem_erase.mpr ⟨hu,h⟩
  by_cases hx : x ∈ s.src
  · by_cases hz : x ∈ s.mid
    · have hy : y = u ∩ (s.mid ∪ s.dst) := by ext v; simp [hm,hx,hz]
      rw [hy]
      exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hd))
    · have hy : y = u ∩ s.mid := by ext v; simp [hm,hx,hz]
      rw [hy]
      exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hd)))
  · by_cases hz : x ∈ s.mid
    · have hy : y = u ∩ s.dst := by ext v; simp [hm,hx,hz]
      rw [hy]
      exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hd)))
    · have hy : y = ∅ := by ext v; simp [hm,hx,hz]
      rw [hy]
      exact mem_insert_self _ _

theorem alphabet_subset (s : Masks n) (N : Input n) (l r : Finset (Fin n)) :
    alphabet (prune s N) l r ⊆ expand s (alphabet N l r) := by
  intro u hu
  rcases mem_insert.mp hu with h|h
  · rw [h]
    exact mem_insert_self _ _
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact row_mem s N x r (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx)))
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact row_mem s N x l (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx)))

theorem letters_bound (s : Masks n) (N : Input n) (vs : List (Fin n)) :
    letters (prune s N) vs + 2 ≤ 3*letters N vs :=
  (Nat.add_le_add_right (card_le_card (alphabet_subset s N _ _)) 2).trans
    (expand_bound s (mem_insert_self _ _))

end DyadicRank.MomentTransfer
