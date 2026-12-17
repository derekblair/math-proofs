import MathProofs.CHLocal.Graph
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Unordered triples inducing exactly one arc -/

noncomputable section
open Finset
open scoped Classical

namespace CHLocal.Digraph

variable {V : Type} (D : Digraph V)

/-- Exactly one ordered pair in the three-element set is an arc. -/
def SingleTriple (s : Finset V) : Prop :=
  s.card = 3 ∧ ∃ x ∈ s, ∃ y ∈ s, D.arc x y ∧
    ∀ u ∈ s, ∀ w ∈ s, D.arc u w → u = x ∧ w = y

private theorem distinct {x y z : V} (he : D.arc x y)
    (hx : D.unrelated x z) (hy : D.unrelated y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact D.asymm he he
  · rintro rfl
    exact hy.2 he
  · rintro rfl
    exact hx.1 he

private theorem unique_arc {x y z : V} (he : D.arc x y)
    (hx : D.unrelated x z) (hy : D.unrelated y z) :
    ∀ u ∈ ({x, y, z} : Finset V), ∀ w ∈ ({x, y, z} : Finset V),
      D.arc u w → u = x ∧ w = y := by
  intro u hu w hw h
  simp only [mem_insert, mem_singleton] at hu hw
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  · exact False.elim (D.asymm h h)
  · exact ⟨rfl, rfl⟩
  · exact False.elim (hx.1 h)
  · exact False.elim (D.asymm he h)
  · exact False.elim (D.asymm h h)
  · exact False.elim (hy.1 h)
  · exact False.elim (hx.2 h)
  · exact False.elim (hy.2 h)
  · exact False.elim (D.asymm h h)

variable [Fintype V]

def singleSets : Finset (Finset V) := univ.filter D.SingleTriple

private def marked : Finset (Σ _x : V, Σ _y : V, V) :=
  univ.sigma fun x => (D.out x).sigma fun y =>
    univ.filter fun z => D.unrelated x z ∧ D.unrelated y z

private theorem mem_marked {x y z : V} :
    ⟨x, y, z⟩ ∈ D.marked ↔ D.arc x y ∧ D.unrelated x z ∧ D.unrelated y z := by
  simp [marked]

private theorem marked_card : D.singles = D.marked.card := by
  simp [marked, singles, card_sigma, Nat.cast_sum]

/-- Forgetting the order of the marked triple is bijective.
The isolated vertex cannot be either endpoint of its unique arc. -/
theorem singles_eq_card : D.singles = D.singleSets.card := by
  rw [D.marked_card]
  apply congrArg Nat.cast
  refine card_bij (fun a _ => {a.1, a.2.1, a.2.2}) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ha
    obtain ⟨he, hx, hy⟩ := D.mem_marked.mp ha
    obtain ⟨hxy, hxz, hyz⟩ := D.distinct he hx hy
    exact mem_filter.mpr ⟨mem_univ _, card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩,
      x, by simp, y, by simp, he, D.unique_arc he hx hy⟩
  · rintro ⟨x, y, z⟩ ha ⟨u, v, w⟩ hb heq
    change ({x, y, z} : Finset V) = {u, v, w} at heq
    obtain ⟨he, hx, hy⟩ := D.mem_marked.mp ha
    obtain ⟨hf, _, _⟩ := D.mem_marked.mp hb
    obtain ⟨hux, hvy⟩ := D.unique_arc he hx hy u (by rw [heq]; simp)
      v (by rw [heq]; simp) hf
    subst u
    subst v
    obtain ⟨_, hxz, hyz⟩ := D.distinct he hx hy
    have hz : z ∈ ({x, y, w} : Finset V) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton, hxz.symm, hyz.symm, false_or] at hz
    subst w
    rfl
  · intro s hs
    obtain ⟨hc, x, hx, y, hy, he, hu⟩ := (mem_filter.mp hs).2
    have hxy : x ≠ y := by
      rintro rfl
      exact D.asymm he he
    obtain ⟨z, hz, hout⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x, y} : Finset V).card < s.card by simp [hc, hxy])
    have hzx : z ≠ x := fun h => hout (by simp [h])
    have hzy : z ≠ y := fun h => hout (by simp [h])
    have hmark : (⟨x, y, z⟩ : Σ _x : V, Σ _y : V, V) ∈ D.marked := by
      exact D.mem_marked.mpr ⟨he, ⟨fun h => hzy (hu _ hx _ hz h).2,
        fun h => hzx (hu _ hz _ hx h).1⟩, ⟨fun h => hzy (hu _ hy _ hz h).2,
        fun h => hzx (hu _ hz _ hy h).1⟩⟩
    refine ⟨⟨x, y, z⟩, hmark, ?_⟩
    change ({x, y, z} : Finset V) = s
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    · exact le_of_eq (hc.trans (card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩).symm)

end CHLocal.Digraph
