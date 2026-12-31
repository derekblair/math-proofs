import MathProofs.HasseJump.BagDetourSplit

/-! # A stable envelope inside any width certificate

The co-occurrence relation of the given bags is an initial envelope.
Minimize the number of ordered pairs among envelopes contained in it.
Dividing along a clique preserves every envelope condition, so the
minimum already respects every such separation of the input graph.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {R : Fin n → Fin n → Prop}

/-- Reuse the same decomposition for co-occurrence itself. This allows
the pivot lemma to use its edges both inside the region and at contacts. -/
theorem envelope_of_bags (sub : ∀ x y, G x y = true → R x y)
    (T : Decomposition R k) : Envelope G k (Profile.together T) := by
  let D : Decomposition (Profile.together T) k :=
    ⟨T.Node,T.finite,T.height,T.forest,T.bag,T.small,T.home,T.occurs,
      T.above,T.connected,fun _ _ e => e⟩
  constructor
  · exact fun x y e => T.edge x y (sub x y e)
  · intro x y e
    obtain ⟨i,hx,hy⟩ := e
    exact ⟨i,hy,hx⟩
  · intro B cl
    exact Profile.clique_bound T cl
  intro C B con ne cl touch
  exact Profile.pivot D con ne cl touch

/-- The stable relation introduces no pair absent from the starting
envelope. The finite minimization is used only for existence. -/
theorem Envelope.stabilize (base : Envelope G k R) :
    ∃ H, Envelope G k H ∧ Stable G H ∧ (∀ x y, H x y → R x y) := by
  classical
  let pairs := fun H : Fin n → Fin n → Prop =>
    (univ : Finset (Fin n × Fin n)).filter (fun p => H p.1 p.2)
  let sizes := {m : ℕ | ∃ H, Envelope G k H ∧
    (∀ x y, H x y → R x y) ∧ (pairs H).card = m}
  have inhabited : sizes.Nonempty := ⟨_,R,base,fun _ _ h => h,rfl⟩
  obtain ⟨H,e,inside,least⟩ := csInf_mem (s := sizes) inhabited
  refine ⟨H,e,?_,inside⟩
  intro S f cl sep x y xy hx hy
  let F := divide H S f
  have good : Envelope G k F := e.divide_ok cl sep
  have sub : ∀ u v, F u v → H u v := fun _ _ h => h.1
  have le : (pairs H).card ≤ (pairs F).card := by
    rw [least]
    exact Nat.sInf_le (s := sizes) ⟨F,good,fun u v h => inside u v (sub u v h),rfl⟩
  have same : pairs F = pairs H := by
    refine eq_of_subset_of_card_le ?_ le
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,sub _ _ (mem_filter.mp hp).2⟩
  have hit : (x,y) ∈ pairs F := by
    rw [same]
    exact mem_filter.mpr ⟨mem_univ _,xy⟩
  have keep : divide H S f x y := (mem_filter.mp hit).2
  exact (keep.2.resolve_left hx).resolve_left hy

theorem stable_exists (sub : ∀ x y, G x y = true → R x y)
    (T : Decomposition R k) : ∃ H, Envelope G k H ∧ Stable G H := by
  obtain ⟨H,e,stable,_⟩ := (envelope_of_bags sub T).stabilize
  exact ⟨H,e,stable⟩

end HasseJump.Frontier.Detour
