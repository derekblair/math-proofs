import HeavyCoreErdosGallai

namespace StrongCliqueWeighted
variable {W : Type*}

/-- Lift a positive even length less than the heavy core cardinality
to a simple ambient path whose vertices stay in the core and free set. -/
theorem ambient_heavy_even_path [DecidableEq W] (G H : SimpleGraph W)
    [DecidableRel H.Adj] (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (I Z : Finset W) (k : ℕ) (hk : 3 ≤ k)
    (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (s : ℕ) (hs : 0 < s) (heven : s % 2 = 0) (hsize : s < I.card)
    (hcap : s ≤ 2*k) :
    ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧
      ∃ p : G.Walk a b, p.IsPath ∧ p.length = s ∧
        ∀ v ∈ p.support, v ∈ I ∨ v ∈ Z := by
  let V := {x : W // x ∈ I}
  let U := {x : W // x ∈ Z}
  let v : V → W := Subtype.val
  let u : U → W := Subtype.val
  have hinj : Function.Injective (Sum.elim v u) := by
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
  classical
  let B := G.comap (Sum.elim v u)
  let f : B →g G := SimpleGraph.Hom.comap (Sum.elim v u) G
  let w := fun a b : V ↦ if G.Adj (v a) (v b) then 1 else 2
  have hsym : ∀ a b, w a b = w b a := by
    intro a b
    have he : G.Adj (v a) (v b) ↔ G.Adj (v b) (v a) := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    simp [w, he]
  have hw : ∀ a b, w a b = 1 ∨ w a b = 2 := by
    intro a b
    by_cases he : G.Adj (v a) (v b) <;> simp [w, he]
  have h₁ : ∀ a b, a ≠ b → w a b = 1 → B.Adj (Sum.inl a) (Sum.inl b) := by
    intro a b _ hh
    change G.Adj (v a) (v b)
    by_contra hneg
    simp [w, hneg] at hh
  have h₂ : SpareExterior B w k := by
    apply spareExterior_of_finset
    intro a b he hh
    have ha : ¬G.Adj (v a) (v b) := by
      intro hadj
      simp [w, hadj] at hh
    exact supply a b he ha


  have hc : Fintype.card V = I.card := by simpa [V]
  obtain ⟨l,hn,hl⟩ := exists_even_path_fintype w hw s hs heven (by omega)
  cases l with
  | nil => simp [pathWeight] at hl; omega
  | cons a t =>
    have hne : t ≠ [] := by
      intro h
      subst t
      simp [pathWeight] at hl
      omega
    let b := (a::t).getLast (by simp)
    have hb : b ∈ t := by
      change (a::t).getLast _ ∈ t
      rw [List.getLast_cons hne]
      exact List.getLast_mem hne
    have hab : a ≠ b := fun he ↦ (List.nodup_cons.mp hn).1 (he.symm ▸ hb)
    have hd := twice_doubled_le_weight w (a::t)
    have hc' : doubled w (a::t) ≤ k := by omega
    obtain ⟨p,hpL,hpC,hpN,_⟩ :=
      lift_weighted_walk B w k hw h₁ h₂ a t (nodup_chain_ne _ hn) hc'
    have hpND : p.support.Nodup := nodup_of_projections _ (hpC.symm ▸ hn) hpN
    have hf : Function.Injective f := hinj
    let gp : G.Walk (v a) (v b) := p.map f
    have hgs : gp.support = p.support.map f := SimpleGraph.Walk.support_map f p
    have hgL : gp.length = p.length := SimpleGraph.Walk.length_map f p
    have hgN : gp.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      exact hgs.symm ▸ hpND.map hf
    refine ⟨v a,a.property,v b,b.property,(fun he ↦ hab (Subtype.ext he)),gp,hgN,
      hgL.trans (hpL.trans hl),?_⟩
    intro x hx
    rw [hgs] at hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    cases z with
    | inl a => exact Or.inl a.property
    | inr b => exact Or.inr b.property

#print axioms ambient_heavy_even_path
end StrongCliqueWeighted
