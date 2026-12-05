import HeavyCore

namespace StrongCliqueWeighted

variable {V U W : Type*}

/-- A long path of missing core edges forces an actual even cycle in the
ambient graph whenever missing edges have the required exterior supply. -/
theorem ambient_cycle_of_missing_path [Fintype V] (G : SimpleGraph W)
    (v : V → W) (u : U → W) (hinj : Function.Injective (Sum.elim v u))
    (k : ℕ) (hk : 3 ≤ k) (hc : k < Fintype.card V)
    (hcommon : ∀ a b, a ≠ b → ¬G.Adj (v a) (v b) →
      ∃ s : Finset U, k ≤ s.card ∧
        ∀ x ∈ s, G.Adj (v a) (u x) ∧ G.Adj (u x) (v b))
    (p : List V) (hn : p.Nodup)
    (hr : p.IsChain (fun a b ↦ ¬ G.Adj (v a) (v b)))
    (hql : Fintype.card V ≤ 2*k-1) (hroom : 2*k+1 ≤ Fintype.card V + p.length) :
    ∃ x : W, ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 2*k := by
  classical
  let H := G.comap (Sum.elim v u)
  let f : H →g G := SimpleGraph.Hom.comap (Sum.elim v u) G
  let w := fun a b : V ↦ if G.Adj (v a) (v b) then 1 else 2
  have hsym : ∀ a b, w a b = w b a := by
    intro a b
    have he : G.Adj (v a) (v b) ↔ G.Adj (v b) (v a) := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    simp [w, he]
  have hw : ∀ a b, w a b = 1 ∨ w a b = 2 := by
    intro a b
    by_cases he : G.Adj (v a) (v b) <;> simp [w, he]
  have h₁ : ∀ a b, a ≠ b → w a b = 1 → H.Adj (Sum.inl a) (Sum.inl b) := by
    intro a b _ hh
    change G.Adj (v a) (v b)
    by_contra hneg
    simp [w, hneg] at hh
  have h₂ : SpareExterior H w k := by
    apply spareExterior_of_finset
    intro a b he hh
    have ha : ¬G.Adj (v a) (v b) := by
      intro hadj
      simp [w, hadj] at hh
    exact hcommon a b he ha

  let d := 2*k+1-Fintype.card V
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hd' : d ≤ k := by dsimp [d]; omega
  have hdp : d ≤ p.length := by dsimp [d]; omega
  have hsum : 2*k+1 ≤ Fintype.card V + d := by dsimp [d]; omega
  have hlen : (p.take d).length = d := by simp [List.length_take, Nat.min_eq_left hdp]
  have hnn : (p.take d).Nodup := hn.sublist (List.take_sublist _ _)
  have hrr : Red w (p.take d) := by
    apply (hr.take d).imp
    intro a b hn
    simp [w, hn]
  have hne : p.take d ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
    omega
  obtain ⟨a, t, he⟩ := List.exists_cons_of_ne_nil hne
  rw [he] at hlen hnn hrr
  have hcw := red_path_forces_cycle w hsym hw k hk hc a t hnn hrr
    (by omega) (by omega) (by omega)
  obtain ⟨x,c,hc',hl⟩ := cycle_lift H w k hk hw h₁ h₂ hcw
  have hf : Function.Injective f := hinj
  exact ⟨f x, c.map f,
    (SimpleGraph.Walk.isCycle_map_iff_of_injective hf).2 hc', by simpa using hl⟩

/-- The missing-edge graph on heavy roots contains no simple path on
(2k+1−|I|) or more vertices when k < |I| ≤ 2k−1. -/
theorem no_long_missing_path_on_heavy_core [DecidableEq W]
    (G H : SimpleGraph W) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (I Z : Finset W) (k : ℕ)
    (hk : 3 ≤ k) (hq : k < I.card) (hI : I.card ≤ 2*k-1)
    (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (p : List {x : W // x ∈ I}) (hn : p.Nodup)
    (hr : p.IsChain (fun a b ↦ ¬ G.Adj a.val b.val)) :
    I.card + p.length < 2*k+1 := by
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

  have hc : Fintype.card V = I.card := by simpa [V]
  by_contra he
  apply hno
  exact ambient_cycle_of_missing_path G v u hsum k hk (by omega) supply
    p hn hr (by omega) (by omega)

#print axioms no_long_missing_path_on_heavy_core

end StrongCliqueWeighted
