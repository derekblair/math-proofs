namespace EGCellCounts
variable {V I : Type*}

theorem hex_short_forward :
    ∀ x y : Fin 6, x≠y →
      (y=cyclicStep x ∨ y=cyclicStep (cyclicStep x) ∨ y=cyclicStep (cyclicStep (cyclicStep x))) ∨
      (x=cyclicStep y ∨ x=cyclicStep (cyclicStep y) ∨ x=cyclicStep (cyclicStep (cyclicStep y))) := by
  decide

theorem hex_get_inj_of_local (n : Nat) (h : n=6) (z : Fin n→V)
    (h1 : ∀ x, z x≠z (cyclicStep x))
    (h2 : ∀ x, z x≠z (cyclicStep (cyclicStep x)))
    (h3 : ∀ x, z x≠z (cyclicStep (cyclicStep (cyclicStep x)))) :
    Function.Injective z := by
  subst n
  intro x y hz
  by_contra hne
  rcases hex_short_forward x y hne with h|h
  · rcases h with rfl|rfl|rfl
    · exact h1 x hz
    · exact h2 x hz
    · exact h3 x hz
  · rcases h with rfl|rfl|rfl
    · exact h1 y hz.symm
    · exact h2 y hz.symm
    · exact h3 y hz.symm

theorem hex_nodup_from_girth (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b, (a,b)∈pairs (r i) → G.Adj a b)
    (nb : ∀ x, vertex r ((step r).symm x) ≠ vertex r (step r x))
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 6 ≤ w.length)
    (i : I) (hi : (r i).length=6) : (r i).Nodup := by
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  apply List.nodup_iff_injective_get.mpr
  apply hex_get_inj_of_local (r i).length hi
  · intro j
    exact (ge ⟨i,j⟩).ne
  · intro j
    simpa only [Equiv.symm_apply_apply] using nb (step r ⟨i,j⟩)
  · intro j he
    let s : Slot r := ⟨i,j⟩
    have ha := ge s
    have hb := ge (step r s)
    have hc := ge (step r (step r s))
    change vertex r s = vertex r (step r (step r (step r s))) at he
    rw [← he] at hc
    let q := SimpleGraph.Walk.cons hb (.cons hc .nil)
    have cycle : (SimpleGraph.Walk.cons ha q).IsCycle := by
      apply OppositeHexAtlas.simple_close_cons G ha q
      · rfl
      · simp [q,SimpleGraph.Walk.support,ha.ne,Ne.symm ha.ne,hb.ne,hc.ne]
      · exact Ne.symm hc.ne
    have lg := girth _ _ cycle
    change 6≤3 at lg
    omega

#print axioms hex_nodup_from_girth
#print axioms hex_short_forward
#print axioms hex_get_inj_of_local
end EGCellCounts
