import HeavySupply

namespace StrongCliqueWeighted
variable {W : Type*}

/-- Strong adjacency between vertex-disjoint selected edges of H, using
connections from the ambient graph G. -/
def StrongSelection (G H : SimpleGraph W) : Prop :=
  ∀ {a x b y : W}, H.Adj a x → H.Adj b y →
    a ≠ b → a ≠ y → x ≠ b → x ≠ y →
    G.Adj a b ∨ G.Adj a y ∨ G.Adj x b ∨ G.Adj x y

/-- A core of 2k−1 vertices with high selected exterior degree in a
strong clique must be complete in the ambient C_(2k)-free graph.
This no longer assumes the ambient common-neighbor supply separately. -/
theorem heavy_core_is_complete [DecidableEq W] (G H : SimpleGraph W)
    [DecidableRel H.Adj] (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (I Z : Finset W) (k : ℕ) (hk : 3 ≤ k) (hI : I.card = 2*k-1)
    (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    ∀ a ∈ I, ∀ b ∈ I, a ≠ b → G.Adj a b := by
  let V := {x : W // x ∈ I}
  let U := {x : W // x ∈ Z}
  let v : V → W := Subtype.val
  let u : U → W := Subtype.val
  have hsum : Function.Injective (Sum.elim v u) := by
    intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        have h : a.val = b.val := he
        exact (hIZ a.val a.property (h.symm ▸ b.property)).elim
    | inr a =>
      cases y with
      | inl b =>
        have h : a.val = b.val := he
        exact (hIZ b.val b.property (h ▸ a.property)).elim
      | inr b => exact congrArg Sum.inr (Subtype.ext he)
  have hc : Fintype.card V = 2*k-1 := by simpa [V]
  have supply : ∀ a b : V, a ≠ b → ¬G.Adj (v a) (v b) →
      ∃ s : Finset U, k ≤ s.card ∧
        ∀ x ∈ s, G.Adj (v a) (u x) ∧ G.Adj (u x) (v b) := by
    intro a b hab hn
    have hneq : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
    let X := Z.filter (H.Adj a.val)
    let Y := Z.filter (H.Adj b.val)
    have hxZ : X ⊆ Z := Finset.filter_subset _ _
    have hyZ : Y ⊆ Z := Finset.filter_subset _ _
    obtain ⟨C, hCc, hC⟩ := common_neighbors_of_two_heavy G a.val b.val Z X Y k hk
      hneq (hIZ _ a.property) (hIZ _ b.property) hn hxZ hyZ
      (hheavy _ a.property) (hheavy _ b.property)
      (fun x hx ↦ hHG (Finset.mem_filter.mp hx).2)
      (fun y hy ↦ hHG (Finset.mem_filter.mp hy).2) (by
        intro x hx y hy hxy
        apply hstrong (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hneq
        · intro h
          exact hIZ _ a.property (h.symm ▸ hyZ hy)
        · intro h
          exact hIZ _ b.property (h ▸ hxZ hx)
        · exact hxy) hno
    let e : {z : W // z ∈ C} ↪ U :=
      ⟨fun z ↦ ⟨z.val, (hC z.val z.property).1⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : U ↦ z.val) h)⟩
    refine ⟨C.attach.map e, by simpa, ?_⟩
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact (hC z.val z.property).2
  intro a ha b hb hab
  exact ambient_complete_core_of_no_cycle G v u hsum k hk hc supply hno
    ⟨a,ha⟩ ⟨b,hb⟩ (fun e ↦ hab (congrArg Subtype.val e))

#print axioms heavy_core_is_complete

end StrongCliqueWeighted
