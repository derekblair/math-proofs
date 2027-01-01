import MathProofs.HasseJump.BagLeafManyComplete

/-! # Actual directory sizes with the automatic prices of a linked guide -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

variable {m n k : ℕ} {G : Fin n → Fin n → Bool} {U S D : Area n}
  {kids : Fin m → Rose n} {d : Rose n}

theorem guarded_child (link : (Rose.node U kids).Linked) (cov : (Rose.node U kids).Covers G)
    (sub : S ⊆ U) (cut : Select.Guards G (Rose.node U kids).names S) (i : Fin m) :
    Select.Guards G (kids i).names ((kids i).names ∩ U) := by
  intro x p y q e
  left
  refine mem_inter.mpr ⟨p,?_⟩
  have inside : x ∈ (Rose.node U kids).names :=
    side_le U (fun j => (kids j).names) i p
  by_cases h : y ∈ (Rose.node U kids).names
  · rcases cov x inside y h e with w | ⟨j,t⟩
    · exact w.1
    have ne : i ≠ j := by
      rintro rfl
      exact q t.inside.2
    exact link.2.2 _ _ ne (mem_inter.mpr ⟨p,t.inside.1⟩)
  rcases cut x inside y h e with a | b
  · exact sub a
  exact (h (mem_region.mpr (.inl (sub b)))).elim

theorem at_price (k : ℕ) (cut : Select.Guards G D S) :
    Edit.Cheap (directoryConfig G k D S) S.card :=
  fun C _ => (Price.price_adhesion cut C).trans (card_le_card sdiff_subset)

theorem supplied (k : ℕ) (link : d.Linked) (cov : d.Covers G) (sub : S ⊆ d.bag) :
    records (network G k d S link cov sub) ⊆ outputs G k d.names S := by
  cases d
  rw [network,Rose.build]
  exact records_subset

theorem node_bound (k : ℕ) (link : (Rose.node U kids).Linked) (cov : (Rose.node U kids).Covers G)
    (sub : S ⊆ U) (cut : Select.Guards G (Rose.node U kids).names S) :
    ((vectors m fun i => records (network G k (kids i) ((kids i).names ∩ U)
      (link.1 i) (cov.child link i) (link.2.1 i))).map fun s =>
        (directory U (outputs G k (Rose.node U kids).names S) s).length).sum ≤
      2^(90*(U.card + cube S + ∑ i, cube ((kids i).names ∩ U))) :=
  available_bound (Rose.site link sub)
    (fun i => network G k (kids i) _ (link.1 i) (cov.child link i) (link.2.1 i))
    (fun i => directoryConfig G k (kids i).names ((kids i).names ∩ U))
    (directoryConfig G k (Rose.node U kids).names S)
    (fun i => supplied k (link.1 i) (cov.child link i) (link.2.1 i)) (fun i => at_price k (guarded_child link cov sub cut i))
    (at_price k cut)

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
