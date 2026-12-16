namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem one_pent_occurrence (ring : I→List V)
    {s t : HexDensity.Side (fun i => (ring i).length)}
    (hs : (ring s.1).length=5) (hn : (ring s.1).Nodup)
    (hface : t.1=s.1) (h : samePhysicalSide ring s t) : t=s := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  change j=i at hface
  subst j
  obtain ⟨a,b,c,d,e,hr⟩ := length_five_form (ring i) hs
  have nn : [a,b,c,d,e].Nodup := hr ▸ hn
  change (ring i).length=5 at hs
  let x' := Fin.cast hs x
  let y' := Fin.cast hs y
  have hx : x.val=x'.val := rfl
  have hy : y.val=y'.val := rfl
  obtain ⟨p,q,hp,hq⟩ := h
  change (rawPairs (ring i))[x.val]? = some (p,q) at hp
  change (rawPairs (ring i))[y.val]? = some (p,q) ∨
    (rawPairs (ring i))[y.val]? = some (q,p) at hq
  rw [hr,hx] at hp
  rw [hr,hy] at hq
  suffices hh : x' = y' by
    have hxy : x=y := Fin.ext (hx.trans ((congrArg Fin.val hh).trans hy.symm))
    subst y
    rfl
  generalize x' = xx at hp ⊢
  generalize y' = yy at hq ⊢
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nn
  fin_cases xx <;> fin_cases yy <;> simp [rawPairs] at hp hq ⊢ <;> grind


theorem dirty_pentagon_has_long_side (G : SimpleGraph V) (ring : I→List V)
    (adj : ∀ i a b, (a,b)∈rawPairs (ring i) → G.Adj a b)
    (lower : ∀ i, 5≤(ring i).length)
    (simple : ∀ i, (ring i).length=5 → (ring i).Nodup)
    (proper : ∀ i j, i≠j → (ring i).length=5 → (ring j).length=5 →
      ProperFaces (ring i) (ring j))
    (no8 : ∀ u (w : G.Walk u u), w.IsCycle → w.length≠8)
    (mate : Slot ring→Slot ring)
    (other : ∀ s, mate s≠s)
    (sides : ∀ s, samePhysicalSide ring s (mate s))
    (i : I) (h5 : (ring i).length=5)
    (dirty : ¬∀ k : Fin (ring i).length, (ring (mate ⟨i,k⟩).1).length=6) :
    ∃ s : Slot ring, s.1=i ∧ 7≤(ring (mate s).1).length := by
  classical
  push_neg at dirty
  obtain ⟨k,hn⟩ := dirty
  let s : Slot ring := ⟨i,k⟩
  let t := mate s
  have ht : t.1≠i := by
    intro he
    exact other s (one_pent_occurrence ring h5 (simple i h5) he (sides s))
  have hole : (ring t.1).length≠5 := by
    intro h5'
    obtain ⟨a,b,ha,hb⟩ := sides s
    have T₁ : Touch (ring i) a b := .inl (List.mem_of_getElem? ha)
    have T₂ : Touch (ring t.1) a b := by
      rcases hb with hb|hb
      · exact .inl (List.mem_of_getElem? hb)
      · exact .inr (List.mem_of_getElem? hb)
    obtain ⟨u,w,hw,hl⟩ := adjacent_pentagons_C8 G (ring i) (ring t.1)
      h5 h5' (simple i h5) (simple t.1 h5') (proper i t.1 (Ne.symm ht) h5 h5')
      a b T₁ T₂ (adj i) (adj t.1)
    exact no8 u w hw hl
  refine ⟨s,rfl,?_⟩
  have hl := lower t.1
  change (ring t.1).length ≠ 6 at hn
  change 7≤(ring t.1).length
  omega

#print axioms one_pent_occurrence
#print axioms dirty_pentagon_has_long_side
end ChartGates
