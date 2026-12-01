import Mathlib

namespace EGThreeDefects
open SimpleGraph

universe u
variable {V : Type u} {L A B : SimpleGraph V} {r : V}

private theorem left_edges_until_root
    (hcover : ∀ ⦃x y : V⦄, L.Adj x y → A.Adj x y ∨ B.Adj x y)
    (hsep : ∀ ⦃x : V⦄, x ∈ A.support → x ∈ B.support → x = r)
    {x y : V} (p : L.Walk x y) :
    x ∈ A.support → r ∉ p.support.dropLast → ∀ e ∈ p.edges, e ∈ A.edgeSet := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    intro hx hr e he
    have hr' : r ∉ x :: q.support.dropLast := by
      simpa only [Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil] using hr
    have ha : A.Adj x y := by
      rcases hcover h with ha | hb
      · exact ha
      · have hxr := hsep hx hb.mem_support_left
        exact (hr' (List.mem_cons.mpr (Or.inl hxr.symm))).elim
    rw [Walk.edges_cons] at he
    rcases List.mem_cons.mp he with hhead | hrest
    · subst e
      exact (SimpleGraph.mem_edgeSet A).mpr ha
    · exact ih ha.mem_support_right (fun hm => hr' (List.mem_cons.mpr (Or.inr hm))) e hrest

private theorem cycle_tail_avoids_root
    {x : V} (p : L.Walk x x) (hp : p.IsCycle) (hroot : x = r ∨ r ∉ p.support) :
    r ∉ p.tail.support.dropLast := by
  have htail : ¬ p.tail.Nil := Walk.not_nil_of_ne (p.adj_snd hp.not_nil).ne.symm
  have hconcat : p.tail.support.dropLast ++ [x] = p.tail.support := by
    simpa only [p.tail.support_dropLast htail] using p.tail.support_dropLast_concat htail
  rcases hroot with hxr | hr
  · subst x
    have hn : (p.tail.support.dropLast ++ [r]).Nodup :=
      hconcat.symm ▸ hp.isPath_tail.support_nodup
    rw [List.nodup_append'] at hn
    exact fun hm => hn.2.2 hm (by simp)
  · intro hm
    apply hr
    rw [← p.cons_support_tail hp.not_nil]
    apply List.mem_cons.mpr
    right
    rw [← hconcat]
    exact List.mem_append.mpr (Or.inl hm)

private theorem cycle_left_of_first_edge
    (hcover : ∀ ⦃x y : V⦄, L.Adj x y → A.Adj x y ∨ B.Adj x y)
    (hsep : ∀ ⦃x : V⦄, x ∈ A.support → x ∈ B.support → x = r)
    {x : V} (p : L.Walk x x) (hp : p.IsCycle)
    (hroot : x = r ∨ r ∉ p.support) (ha : A.Adj x p.snd) :
    ∀ e ∈ p.edges, e ∈ A.edgeSet := by
  intro e he
  rw [← p.cons_tail_eq hp.not_nil, Walk.edges_cons] at he
  rcases List.mem_cons.mp he with hhead | hrest
  · subst e
    exact (SimpleGraph.mem_edgeSet A).mpr ha
  · exact left_edges_until_root hcover hsep p.tail ha.mem_support_right
      (cycle_tail_avoids_root p hp hroot) e hrest

private theorem cycle_one_side_when_root_at_start_or_absent
    (hcover : ∀ ⦃x y : V⦄, L.Adj x y → A.Adj x y ∨ B.Adj x y)
    (hsep : ∀ ⦃x : V⦄, x ∈ A.support → x ∈ B.support → x = r)
    {x : V} (p : L.Walk x x) (hp : p.IsCycle) (hroot : x = r ∨ r ∉ p.support) :
    (∀ e ∈ p.edges, e ∈ A.edgeSet) ∨ (∀ e ∈ p.edges, e ∈ B.edgeSet) := by
  rcases hcover (p.adj_snd hp.not_nil) with ha | hb
  · exact Or.inl (cycle_left_of_first_edge hcover hsep p hp hroot ha)
  · exact Or.inr (cycle_left_of_first_edge (by intro a b h; exact (hcover h).symm)
      (by intro a hB hA; exact hsep hA hB) p hp hroot hb)

/-- If two simple graphs overlap in support at most at one root, every union
cycle is wholly in one summand. This is the edge-level form of 1-sum containment. -/
theorem cycle_edges_of_one_sum [DecidableEq V] (A B : SimpleGraph V) (r : V)
    (hsep : ∀ ⦃x : V⦄, x ∈ A.support → x ∈ B.support → x = r)
    {x : V} (p : (A ⊔ B).Walk x x) (hp : p.IsCycle) :
    (∀ e ∈ p.edges, e ∈ A.edgeSet) ∨ (∀ e ∈ p.edges, e ∈ B.edgeSet) := by
  have hcover : ∀ ⦃x y : V⦄, (A ⊔ B).Adj x y → A.Adj x y ∨ B.Adj x y :=
    by intro a b h; exact h
  by_cases hr : r ∈ p.support
  · have hrot := cycle_one_side_when_root_at_start_or_absent hcover hsep
      (p.rotate r hr) (hp.rotate hr) (Or.inl rfl)
    have hmem : ∀ e ∈ p.edges, e ∈ (p.rotate r hr).edges :=
      fun _ he => (p.rotate_edges r hr).perm.mem_iff.mpr he
    exact hrot.imp (fun h e he => h e (hmem e he)) (fun h e he => h e (hmem e he))
  · exact cycle_one_side_when_root_at_start_or_absent hcover hsep p hp (Or.inr hr)

/-- One-vertex gluing cannot create any new simple cycle length. -/
theorem cycle_of_one_sum [DecidableEq V] (A B : SimpleGraph V) (r : V)
    (hsep : ∀ ⦃x : V⦄, x ∈ A.support → x ∈ B.support → x = r)
    {x : V} (p : (A ⊔ B).Walk x x) (hp : p.IsCycle) :
    (∃ q : A.Walk x x, q.IsCycle ∧ q.length = p.length) ∨
      (∃ q : B.Walk x x, q.IsCycle ∧ q.length = p.length) := by
  rcases cycle_edges_of_one_sum A B r hsep p hp with ha | hb
  · exact Or.inl ⟨p.transfer A ha, hp.transfer ha, p.length_transfer ha⟩
  · exact Or.inr ⟨p.transfer B hb, hp.transfer hb, p.length_transfer hb⟩

#print axioms EGThreeDefects.cycle_edges_of_one_sum
#print axioms EGThreeDefects.cycle_of_one_sum

end EGThreeDefects
