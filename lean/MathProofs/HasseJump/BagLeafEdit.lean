import MathProofs.HasseJump.BagLeafInteriorDirectory

/-! # Charging edits of the outgoing mask

The two sets in the level decrease separately. Each disappearing
mask bit spends a unit of the first difference. Each appearing bit
spends a unit of the second. At a split the children share the
parent's budget of boundary names outside its bag.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
open Finset Slack

variable {n : ℕ} {S B : Area n} {v x y : Cell n}

def gap (C D : Area n) := (C \ D).card + (D \ C).card

@[simp] theorem gap_self (C : Area n) : gap C C = 0 := by simp [gap]

def fresh (S B : Area n) (x : Cell n) := (x.seen ∩ S) \ B

def width (S : Area n) (x : Cell n) := max 1 (belowBag S x).card

theorem edits (sub : x.seen ⊆ v.seen) (link : v.bag ∩ x.seen ⊆ x.bag)
    (bx : x.bag ⊆ x.seen) (bv : v.bag ⊆ v.seen) :
    level S x + gap (v.bag ∩ S) (x.bag ∩ S) ≤ level S v := by
  have a : x.seen ∩ S ⊆ v.seen ∩ S := inter_subset_inter_right sub
  have b : belowBag S x ⊆ belowBag S v := by
    intro z m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨a i,fun h => j (link (mem_inter.mpr ⟨h,(mem_inter.mp i).1⟩))⟩
  have lost : (v.bag ∩ S) \ (x.bag ∩ S) ⊆ (v.seen ∩ S) \ (x.seen ∩ S) := by
    intro z m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    obtain ⟨u,s⟩ := mem_inter.mp i
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨bv u,s⟩,fun h =>
      j (mem_inter.mpr ⟨link (mem_inter.mpr ⟨u,(mem_inter.mp h).1⟩),s⟩)⟩
  have added : (x.bag ∩ S) \ (v.bag ∩ S) ⊆ belowBag S v \ belowBag S x := by
    intro z m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    obtain ⟨u,s⟩ := mem_inter.mp i
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub (bx u),s⟩,
      fun h => j (mem_inter.mpr ⟨h,s⟩)⟩,fun h => (mem_sdiff.mp h).2 u⟩
  have hl := card_le_card lost
  have ha := card_le_card added
  have hs := card_sdiff_add_card_eq_card a
  have hp := card_sdiff_add_card_eq_card b
  unfold level gap
  omega

theorem width_le (link : B ∩ x.seen ⊆ x.bag) (live : active B S x = true) :
    width S x ≤ (fresh S B x).card := by
  refine max_le ?_ (card_le_card ?_)
  · obtain ⟨z,h,m⟩ := not_subset.mp (of_decide_eq_true live)
    exact card_pos.mpr ⟨z,mem_sdiff.mpr ⟨h,m⟩⟩
  intro z m
  obtain ⟨i,j⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨i,fun h => j (link (mem_inter.mpr ⟨h,(mem_inter.mp i).1⟩))⟩

theorem fresh_sum (l : x.seen ⊆ v.seen) (r : y.seen ⊆ v.seen)
    (sep : x.seen ∩ y.seen ⊆ v.bag) :
    (fresh S v.bag x).card + (fresh S v.bag y).card ≤ width S v := by
  have apart : Disjoint (fresh S v.bag x) (fresh S v.bag y) := by
    refine disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (sep (mem_inter.mpr ?_))
    exact ⟨(mem_inter.mp (mem_sdiff.mp i).1).1,(mem_inter.mp (mem_sdiff.mp j).1).1⟩
  rw [← card_union_of_disjoint apart]
  have sub : fresh S v.bag x ∪ fresh S v.bag y ⊆ belowBag S v :=
    union_subset (sdiff_subset_sdiff (inter_subset_inter_right l) Subset.rfl)
      (sdiff_subset_sdiff (inter_subset_inter_right r) Subset.rfl)
  exact (card_le_card sub).trans (le_max_right _ _)

def room (S : Area n) (x : Cell n) := width S x * (2 * level S x + 2)

def budget (S : Area n) := max 1 S.card * (4 * S.card + 2) + S.card

theorem room_bound (S : Area n) (v : Cell n) :
    room S v + gap ∅ (v.bag ∩ S) ≤ budget S := by
  have h : (belowBag S v).card ≤ S.card := card_le_card (sdiff_subset.trans inter_subset_right)
  refine Nat.add_le_add (Nat.mul_le_mul (max_le_max le_rfl h) ?_) ?_
  · have := level_le S v
    omega
  simpa [gap] using (card_le_card (show v.bag ∩ S ⊆ S from inter_subset_right))

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
