import MathProofs.HasseJump.BagLeafInteriorTree

/-! # A distinct cell for each position in the first local derivation

A non-root cell has a name outside the root bag. This persists on descent
by the linking test. At a fork the two sets of possible descendants are
therefore disjoint. The first-discovery round separates the root itself
from *all* descendants, including across unary steps.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Discovery

variable {n d : ℕ} {c : Config n} {L : List (Cell n)} {v x y z : Cell n}
  {A B : Finset (Cell n)}

def region (A : Finset (Cell n)) (v : Cell n) :=
  A.filter fun z => z.seen ⊆ v.seen ∧ (z = v ∨ ¬ z.seen ⊆ v.bag)

theorem outside (link : v.bag ∩ x.seen ⊆ x.bag) (fresh : ¬ x.seen ⊆ v.bag)
    (m : z ∈ region A x) : ¬ z.seen ⊆ v.bag := by
  obtain ⟨_,sub,rfl | h⟩ := mem_filter.mp m
  · exact fresh
  exact fun k => h fun _ u => link (mem_inter.mpr ⟨k u,sub u⟩)

theorem region_sub (le : A ⊆ B) (sub : x.seen ⊆ v.seen)
    (link : v.bag ∩ x.seen ⊆ x.bag) (fresh : ¬ x.seen ⊆ v.bag) :
    region A x ⊆ region B v := by
  intro z m
  obtain ⟨a,h,_⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨le a,h.trans sub,.inr (outside link fresh m)⟩

theorem region_sep (sep : x.seen ∩ y.seen ⊆ v.bag)
    (link : v.bag ∩ x.seen ⊆ x.bag) (fresh : ¬ x.seen ⊆ v.bag) :
    Disjoint (region A x) (region A y) := by
  refine disjoint_left.mpr fun _ l r => outside link fresh l ?_
  exact (subset_inter (mem_filter.mp l).2.1 (mem_filter.mp r).2.1).trans sep

theorem region_room (new : v ∈ B) (miss : v ∉ A) {S : Finset (Cell n)}
    (old : S ⊆ A) (below : S ⊆ region B v) : S.card + 1 ≤ (region B v).card := by
  have off : v ∉ S := fun m => miss (old m)
  rw [← card_insert_of_notMem off]
  exact card_le_card (insert_subset (mem_filter.mpr ⟨new,Subset.rfl,.inl rfl⟩) below)

theorem positions_region (key : v ∈ (Discovery.run (system c L) d).keys) :
    positions ((Discovery.run (system c L) d).read v) ≤
      (region (Discovery.run (system c L) d).keys v).card := by
  induction d generalizing v with
  | zero => exact (notMem_empty _ key).elim
  | succ d ih =>
    let R := system c L
    let I := Discovery.run R d
    let B := (Discovery.run R (d+1)).keys
    have le : I.keys ⊆ B := subset_union_left
    change v ∈ I.keys ∪ Discovery.add R I.keys at key
    change positions (if v ∈ I.keys then I.read v
      else ((Discovery.pick R I.keys v).getD .stop).assemble I.read v) ≤ (region B v).card
    split
    · exact (ih ‹v ∈ I.keys›).trans (card_le_card (filter_subset_filter _ le))
    rename_i miss
    obtain ⟨_,m⟩ := mem_filter.mp ((mem_union.mp key).resolve_left miss)
    cases e : Discovery.pick R I.keys v with
    | none => simp [e] at m
    | some k =>
      have rule : k ∈ (system c L).rules v := List.mem_of_find?_eq_some e
      have ok : k.enabled I.keys = true := List.find?_some e
      cases k with
      | stop => exact card_pos.mpr ⟨v,mem_filter.mpr ⟨key,Subset.rfl,.inl rfl⟩⟩
      | one x =>
        have hit : x ∈ I.keys := of_decide_eq_true ok
        obtain ⟨⟨_,seen,leftOK,_,_⟩,prod,_⟩ := fired_test rule
        have sub : x.seen ⊆ v.seen := by rw [seen]; exact subset_union_left.trans subset_union_right
        have link : v.bag ∩ x.seen ⊆ x.bag := (of_decide_eq_true leftOK).1
        have fresh : ¬ x.seen ⊆ v.bag := of_decide_eq_true prod
        exact (Nat.add_le_add_right (ih hit) 1).trans
          (region_room key miss (filter_subset _ _) (region_sub le sub link fresh))
      | two x y =>
        obtain ⟨a,b⟩ : x ∈ I.keys ∧ y ∈ I.keys := of_decide_eq_true ok
        obtain ⟨⟨_,seen,leftOK,rightOK,sep⟩,prod,_⟩ := fired_test rule
        have l : x.seen ⊆ v.seen := by rw [seen]; exact subset_union_left.trans subset_union_right
        have r : y.seen ⊆ v.seen := by rw [seen]; exact subset_union_right.trans subset_union_right
        have hl : v.bag ∩ x.seen ⊆ x.bag := (of_decide_eq_true leftOK).1
        have hr : v.bag ∩ y.seen ⊆ y.bag := (of_decide_eq_true rightOK).1
        obtain ⟨fl,fr⟩ : ¬ x.seen ⊆ v.bag ∧ ¬ y.seen ⊆ v.bag := of_decide_eq_true prod
        have dis : Disjoint (region I.keys x) (region I.keys y) := region_sep sep hl fl
        have sub := union_subset (region_sub le l hl fl) (region_sub le r hr fr)
        have room := region_room (S := region I.keys x ∪ region I.keys y) key miss (union_subset (filter_subset _ _) (filter_subset _ _)) sub
        rw [card_union_of_disjoint dis] at room
        exact (Nat.add_le_add_right (Nat.add_le_add (ih a) (ih b)) 1).trans room

theorem positions_pool (key : v ∈ (scan c L).keys) :
    positions ((scan c L).read v) ≤ L.toFinset.card :=
  (positions_region (c := c) (L := L) (d := L.toFinset.card) key).trans
    (card_le_card ((filter_subset _ _).trans (contained (system c L) _)))

end HasseJump.Frontier.Detour.Leaf.Port.Interior
