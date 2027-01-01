import MathProofs.HasseJump.BagLeafLayoutChoice

/-! # A layout inside a contracted guide bag

For any minor supported on a union of original bags joined by
affordable edges, obtain a block layout of the minor. The guide
need not cover the improved graph. Only the original cuts are
computed, and the model of the piece may use improved edges.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Select Improve

variable {n k a m : ℕ} {G H : Fin n → Fin n → Bool} {B P U D : Area n}
  {g l r : GuideTree n} {f rep : Fin n → Fin n}

/-- A region contains all strict demands into the subtree. -/
structure Placed (G H : Fin n → Fin n → Bool) (a : ℕ) (rep : Fin n → Fin n)
    (U D P : Area n) (g : GuideTree n) : Prop where
  sub : D ⊆ U
  host : ∀ x ∈ D, rep x ∈ localNames G a g
  outside : ∀ x ∈ U, x ∉ D → rep x ∈ (edgeCut G P g).2
  thin : Thin (induced H U) a D

theorem placed_child (sym : ∀ i j, G i j = G j i) (low : a ≤ k)
    (model : MinorMap (improve G k) H U f) (sectionF : ∀ v ∈ U, f (rep v) = v)
    (place : Placed G H a rep U D P g)
    (top : g.bag = B) (sub : l.names ⊆ g.names) (lift : B ∩ l.names ⊆ l.bag)
    (meet : l.names ∩ r.names ⊆ B)
    (host : ∀ v ∈ D, rep v ∈ B ∪ (attached G a B l ∪ attached G a B r)) :
    assigned G a rep D B l = ∅ ∨ Placed G H a rep U (assigned G a rep D B l) B l := by
  by_cases cheap : toll G B l ≤ a
  · right
    have nested := edge_below (P := P) (G := G) sub top lift
    have outside : ∀ v ∈ U, v ∉ assigned G a rep D B l → rep v ∈ (edgeCut G B l).2 :=
      fun _ m out => assigned_right cheap lift meet host
        (fun x hx off => nested.2 (place.outside x hx off)) m out
    have size := edge_cost.le.trans cheap
    have sep := edge_fits.sep.preserve (size.trans low)
    refine ⟨assigned_sub.trans place.sub,?_,outside,
      ((edgeCut G B l).1 ∩ (edgeCut G B l).2).image f,sep.minor_guard (improve_sym sym)
      model sectionF (fun _ h => assigned_left h) outside,card_image_le.trans size⟩
    intro x hx
    have i := (mem_filter.mp hx).2.1
    rwa [attached,ite_eq_left cheap] at i
  left
  simp [assigned,attached,cheap]

theorem block_card (sectionF : ∀ v ∈ U, f (rep v) = v)
    (sub : D ⊆ U) (host : ∀ x ∈ D, rep x ∈ B) : D.card ≤ B.card := by
  have inside : D ⊆ B.image f :=
    fun x hx => mem_image.mpr ⟨rep x,host x hx,sectionF x (sub hx)⟩
  exact (card_le_card inside).trans card_image_le

theorem pack_child (h : D = ∅ ∨ Placed G H a rep U D P g)
    (recur : Placed G H a rep U D P g → Packs (induced H U) (3*a) m D) :
    Thin (induced H U) a D ∧ Packs (induced H U) (3*a) m D := by
  rcases h with rfl | ok
  · exact ⟨thin_of_small (by simp),.inl rfl⟩
  exact ⟨ok.thin,recur ok⟩

theorem Placed.packs (place : Placed G H a rep U D P g)
    (sym : ∀ i j, G i j = G j i) (symH : ∀ i j, H i j = H j i) (low : a ≤ k)
    (model : MinorMap (improve G k) H U f) (sectionF : ∀ v ∈ U, f (rep v) = v)
    (link : g.Linked) (sizes : ∀ B ∈ g.bags, B.card ≤ m) :
    Packs (induced H U) (3*a) m D := by
  induction g generalizing D P with
  | tip B =>
    have h : ∀ x ∈ D, rep x ∈ B := place.host
    exact Packs.block ((block_card sectionF place.sub h).trans (sizes B (mem_singleton_self _)))
  | fork B l r il ir =>
    obtain ⟨ll,lr,ul,ur,meet⟩ := link
    have host := place.host
    simp only [local_fork] at host
    have rev : ∀ v ∈ D, rep v ∈ B ∪ (attached G a B r ∪ attached G a B l) := by
      rw [union_comm (attached G a B r)]
      exact host
    have hl := placed_child sym low model sectionF place (B := B) (l := l) (r := r)
      rfl (fun _ i => mem_union_right _ (mem_union_left _ i)) ul meet host
    have hr := placed_child sym low model sectionF place (B := B) (l := r) (r := l)
      rfl (fun _ i => mem_union_right _ (mem_union_right _ i)) ur (by rw [inter_comm]; exact meet) rev
    obtain ⟨tl,pl⟩ := pack_child hl (m := m) (fun h =>
      il h ll (fun W i => sizes W (mem_insert_of_mem (mem_union_left _ i))))
    obtain ⟨tr,pr⟩ := pack_child hr (m := m) (fun h =>
      ir h lr (fun W i => sizes W (mem_insert_of_mem (mem_union_right _ i))))
    refine pack_fork (induced_sym symH) place.thin tl tr pl pr
      (union_subset assigned_sub assigned_sub) (assigned_apart sym ⟨ll,lr,ul,ur,meet⟩) ?_
    exact (block_card sectionF (sdiff_subset.trans place.sub)
      (unassigned_local place.host)).trans (sizes B (mem_insert_self _ _))

/-- The image condition is precisely support in the contracted host.
No cut choices, occurrence choices or assignments are hypotheses. -/
theorem minor_packs (sym : ∀ i j, G i j = G j i) (symH : ∀ i j, H i j = H j i)
    (low : a ≤ k) (model : MinorMap (improve G k) H U f)
    (link : g.Linked) (sizes : ∀ B ∈ g.bags, B.card ≤ m)
    (support : U ⊆ (localNames G a g).image f) :
    Packs (induced H U) (3*a) m U := by
  classical
  have existsRep : ∀ v, ∃ x, v ∈ U → x ∈ localNames G a g ∧ f x = v := by
    intro v
    by_cases h : v ∈ U
    · obtain ⟨x,i,j⟩ := mem_image.mp (support h)
      exact ⟨x,fun _ => ⟨i,j⟩⟩
    exact ⟨v,fun m => (h m).elim⟩
  choose rep spec using existsRep
  have place : Placed G H a rep U U ∅ g := by
    refine ⟨subset_rfl,fun x h => (spec x h).1,fun _ h off => (off h).elim,
      ∅,?_,by simp⟩
    exact fun _ _ _ off e => (off (induced_iff.mp e).2.1).elim
  exact place.packs sym symH low model (fun x h => (spec x h).2) link sizes

theorem minor_layout (sym : ∀ i j, G i j = G j i) (symH : ∀ i j, H i j = H j i)
    (low : a ≤ k) (model : MinorMap (improve G k) H U f)
    (link : g.Linked) (sizes : ∀ B ∈ g.bags, B.card ≤ m)
    (support : U ⊆ (localNames G a g).image f) :
    ∃ L, Layout (induced H U) (3*a) L U ∧ ∀ C ∈ L, C.card ≤ m := by
  rcases minor_packs sym symH low model link sizes support with empty | ⟨tr,eq,proper⟩
  · refine ⟨{U},.leaf (mem_singleton_self _),?_⟩
    intro C hc
    rw [show C = U from mem_singleton.mp hc,empty,card_empty]
    exact Nat.zero_le _
  exact ⟨tr.blocks,eq ▸ proper.select.1,proper.select.2⟩

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
