namespace EGCellCounts
variable {V I : Type*}

def closeInTwo {n : Nat} (x y : Fin n) : Prop :=
  (y=cyclicStep x ∨ y=cyclicStep (cyclicStep x)) ∨
    (x=cyclicStep y ∨ x=cyclicStep (cyclicStep y))
instance {n : Nat} {x y : Fin n} : Decidable (closeInTwo x y) := by
  unfold closeInTwo
  infer_instance

theorem short_distance_of_le_five (n : Nat) (lo : 3≤n) (hi : n≤5) :
    ∀ x y : Fin n, x≠y → closeInTwo x y := by
  have hs : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases hs with rfl|rfl|rfl <;> decide

theorem short_lists_nodup (n : Nat) (lo : 3≤n) (hi : n≤5) (z : Fin n→V)
    (h1 : ∀ x, z x≠z (cyclicStep x))
    (h2 : ∀ x, z x≠z (cyclicStep (cyclicStep x))) : Function.Injective z := by
  intro x y he
  by_contra hne
  rcases short_distance_of_le_five n lo hi x y hne with (rfl|rfl)|(rfl|rfl)
  · exact h1 x he
  · exact h2 x he
  · exact h1 y he.symm
  · exact h2 y he.symm

theorem no_one_two_boundary (n : Nat) (lo : 0<n) (hi : n≤2) (z : Fin n→V)
    (h1 : ∀ x, z x≠z (cyclicStep x))
    (h2 : ∀ x, z x≠z (cyclicStep (cyclicStep x))) : False := by
  have h : n=1 ∨ n=2 := by omega
  rcases h with rfl|rfl
  · exact h1 0 rfl
  · exact h2 0 rfl

theorem small_positive_boundary_impossible (G : SimpleGraph V) [BEq V] [LawfulBEq V]
    (r : I→List V) (adj : ∀ i a b, (a,b)∈pairs (r i) → G.Adj a b)
    (nb : ∀ x, vertex r ((step r).symm x) ≠ vertex r (step r x))
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 6≤w.length)
    (i : I) (hpos : 0<(r i).length) (hhi : (r i).length≤5) : False := by
  classical
  let n := (r i).length
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  have h1 (k : Fin n) : (r i).get k ≠ (r i).get (cyclicStep k) := (ge ⟨i,k⟩).ne
  have h2 (k : Fin n) : (r i).get k ≠ (r i).get (cyclicStep (cyclicStep k)) := by
    simpa only [Equiv.symm_apply_apply] using nb (step r ⟨i,k⟩)
  by_cases hsmall : n≤2
  · exact no_one_two_boundary n hpos hsmall (r i).get h1 h2
  have h3 : 3≤n := by omega
  have inj := short_lists_nodup n h3 hhi (r i).get h1 h2
  have nod := List.nodup_iff_injective_get.mpr inj
  let p := List.range n
  have plen : p.length=n := List.length_range
  let v0 := (r i).get ⟨0,hpos⟩
  let f : Nat→V := fun k => (r i).getD k v0
  have hF : p.map f=r i := by
    apply List.ext_getElem
    · simp [p,n]
    · intro k hk hk'
      simp only [p,f,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk',Option.getD_some]
  have hed := ChartGates.loose_edges_preserved [p] f G.Adj (fun _ _ h => G.symm h) (by
    intro l hl a b hab
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hl
    rw [hl,hF] at hab
    exact adj i a b hab)
  have hinj (a b : Nat)
      (ha : ∃ j, OppositeHexAtlas.ed a j∈OppositeHexAtlas.es [p])
      (hb : ∃ j, OppositeHexAtlas.ed b j∈OppositeHexAtlas.es [p]) :
      f a=f b → a=b := by
    obtain ⟨j,ha⟩ := ha
    obtain ⟨k,hb⟩ := hb
    have ham := ChartGates.edge_left_mem_flat [p] a j ha
    have hbm := ChartGates.edge_left_mem_flat [p] b k hb
    have hal : a<n := by simpa [p] using ham
    have hbl : b<n := by simpa [p] using hbm
    exact ChartGates.getD_inj_bounded (r i) v0 nod a b hal hbl
  obtain ⟨u,w,hw,hwl⟩ := OppositeHexAtlas.short_literal_to_walk G [p] p
    (by rwa [plen]) List.nodup_range
    (fun e he => (OppositeHexAtlas.chart_edge_mem [p] e).mpr ⟨p,by simp,he⟩) f (fun a ha b hb => hinj a b ha hb) hed
  have gg := girth u w hw
  rw [hwl,plen] at gg
  omega

#print axioms small_positive_boundary_impossible
#print axioms short_lists_nodup
#print axioms no_one_two_boundary
end EGCellCounts
