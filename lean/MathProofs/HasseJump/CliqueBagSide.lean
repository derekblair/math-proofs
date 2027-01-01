import MathProofs.HasseJump.CliqueBagWidth

/-! # The largest balanced biclique as the second parameter

A deepest home in a complete rectangle has all vertices of the
opposite side in its bag. This gives the lower bound independently
of any expression.
-/

namespace HasseJump.Clique.Biclique
open HasseTreedepth Param Finset

variable {V : Type} {G : V → V → Prop} {w : ℕ}

theorem companions (D : Decomposition G w) {x y : V}
    (depth : D.forest.depth (D.home y) ≤ D.forest.depth (D.home x))
    (edge : G x y ∨ G y x) : y ∈ D.bag (D.home x) := by
  have both : ∃ i, x ∈ D.bag i ∧ y ∈ D.bag i := by
    rcases edge with e | e
    · exact D.edge x y e
    obtain ⟨i,a,b⟩ := D.edge y x e
    exact ⟨i,b,a⟩
  obtain ⟨i,a,b⟩ := both
  have up := D.above i x a
  apply D.connected i (D.home x) y b up
  rcases common_path up (D.above i y b) with h | h
  · exact h
  have eq := (ancestor_depth D.forest h).resolve_right (not_lt.mpr depth)
  rw [eq]
  exact .refl

theorem thin_of_bags (D : Decomposition G w) : Thin G w := by
  classical
  intro A B dis large edges
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  obtain ⟨x,hx,deep⟩ := exists_max_image (A ∪ B) (fun z => D.forest.depth (D.home z))
    ⟨v,mem_union_left _ hv⟩
  have small (C : Finset V) (sub : C ⊆ A ∪ B) (out : x ∉ C)
      (near : ∀ y ∈ C, G x y ∨ G y x) : C.card ≤ w := by
    have inside : insert x C ⊆ D.bag (D.home x) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | m
      · exact D.occurs _
      exact companions D (deep y (sub m)) (near y m)
    have size := (card_le_card inside).trans (D.small (D.home x))
    rw [card_insert_of_notMem out] at size
    exact Nat.le_of_succ_le_succ size
  rcases mem_union.mp hx with a | b
  · exact small B subset_union_right (disjoint_left.mp dis a)
      (fun y m => .inl (edges x a y m))
  exact (large.not_ge (small A subset_union_left (fun h => disjoint_left.mp dis h b)
    (fun y m => .inr (edges y m x b)))).elim

noncomputable def side (G : V → V → Prop) := sInf {d | Thin G d}

variable [Fintype V]

theorem side_spec (G : V → V → Prop) : Thin G (side G) ∧ side G ≤ treewidth G := by
  obtain ⟨D⟩ := treewidth_attained G
  exact ⟨csInf_mem (s := {d | Thin G d}) ⟨_,thin_of_bags D⟩,
    Nat.sInf_le (s := {d | Thin G d}) (thin_of_bags D)⟩

theorem thin_iff (G : V → V → Prop) (d : ℕ) : Thin G d ↔ side G ≤ d := by
  refine ⟨fun h => Nat.sInf_le (s := {b | Thin G b}) h,?_⟩
  intro le A B dis size edges
  exact ((side_spec G).1 A B dis (le.trans_lt size) edges).trans le

noncomputable def parameter (P : Poset) :=
  Search.coverWidth P * max 1 (side (HasseAdj P.code.rel))

theorem sandwich (P : Poset) :
    side (HasseAdj P.code.rel) ≤ treewidth (HasseAdj P.code.rel) ∧
      treewidth (HasseAdj P.code.rel) ≤ 3 * parameter P - 1 :=
  ⟨(side_spec _).2,hasse P (d := max 1 (side (HasseAdj P.code.rel)))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) ((thin_iff _ _).mpr (le_max_right _ _))⟩

theorem parameter_le (P : Poset) {d : ℕ} (h : Thin (HasseAdj P.code.rel) d) :
    parameter P ≤ Search.coverWidth P * max 1 d :=
  Nat.mul_le_mul_left (Search.coverWidth P) (max_le (le_max_left _ _)
    (((thin_iff _ _).mp h).trans (le_max_right _ _)))

/-- A family admits a width bound in its least palette precisely when
the excluded rectangle threshold may be chosen from that palette. -/
theorem bounded_iff (A : Poset → Prop) :
    (∃ f : ℕ → ℕ, ∀ P, A P → treewidth (HasseAdj P.code.rel) ≤ f (Search.coverWidth P)) ↔
      ∃ h : ℕ → ℕ, ∀ P, A P → Thin (HasseAdj P.code.rel) (h (Search.coverWidth P)) := by
  constructor
  · rintro ⟨f,bound⟩
    exact ⟨f,fun P hp => (thin_iff _ _).mpr ((sandwich P).1.trans (bound P hp))⟩
  · rintro ⟨h,thin⟩
    refine ⟨fun k => 3 * (k * max 1 (h k)),fun P hp => ?_⟩
    exact ((sandwich P).2.trans (Nat.sub_le _ _)).trans
      (Nat.mul_le_mul_left 3 (parameter_le P (thin P hp)))

end HasseJump.Clique.Biclique
