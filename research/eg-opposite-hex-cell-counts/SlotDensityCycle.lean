namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
theorem ring_shift_one (a b c d e f : V) :
    RingEquiv [b,c,d,e,f,a] [a,b,c,d,e,f] := by
  let g : Nat→V := fun i => [a,b,c,d,e,f].getD i a
  have hmem : [1,2,3,4,5,0] ∈ hexOrients := by decide
  have h := List.all_eq_true.mp hex_codes_equiv [1,2,3,4,5,0] hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  change RingEquiv (([1,2,3,4,5,0]:List Nat).map g) (hexIndex.map g)
  constructor
  · exact h.1.1.map _
  · rw [doubleEdges_map,doubleEdges_map]
    exact h.1.2.map _
  · rw [doubleWedges_map,doubleWedges_map]
    exact h.2.map _

theorem ring_shift_two (a b c d e f : V) :
    RingEquiv [c,d,e,f,a,b] [a,b,c,d,e,f] := by
  let g : Nat→V := fun i => [a,b,c,d,e,f].getD i a
  have hmem : [2,3,4,5,0,1] ∈ hexOrients := by decide
  have h := List.all_eq_true.mp hex_codes_equiv [2,3,4,5,0,1] hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  change RingEquiv (([2,3,4,5,0,1]:List Nat).map g) (hexIndex.map g)
  constructor
  · exact h.1.1.map _
  · rw [doubleEdges_map,doubleEdges_map]
    exact h.1.2.map _
  · rw [doubleWedges_map,doubleWedges_map]
    exact h.2.map _


theorem cycle_or_density (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    [Fintype I] (ring : I→List V) (h : HexIncidence G.Adj ring)
    (mate : HexDensity.Side (fun i => (ring i).length) →
       HexDensity.Side (fun i => (ring i).length))
    (hm : Function.Involutive mate)
    (other : ∀ s, (ring s.1).length=6 → (mate s).1 ≠ s.1)
    (wire : ∀ s a b, (rawPairs (ring s.1))[s.2.val]? = some (a,b) →
       Touch (ring (mate s).1) a b) :
    letI := Classical.decEq I
    (∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (c.length=4 ∨ c.length=8 ∨ c.length=16)) ∨
    2 * Fintype.card (HexDensity.Good (fun i => (ring i).length)) ≤
      ∑ j : HexDensity.Bad (fun i => (ring i).length), (ring j.val).length := by
  classical
  rcases HexDensity.opposite_or_density (fun i => (ring i).length) mate hm with ⟨i,pat⟩ | dens
  · left
    obtain ⟨a,b,c,d,e,f,hc⟩ := length_six_form (ring i.val) i.property
    let side x := HexDensity.goodSide i x
    let next x := (mate (side x)).1
    have hn (x : Fin 6) : next x ≠ i.val := other (side x) i.property
    have hh (x : Fin 6) (u v : V) (hv : (rawPairs [a,b,c,d,e,f])[x.val]? = some (u,v)) :
        Touch (ring (next x)) u v := by
      apply wire (side x)
      change (rawPairs (ring i.val))[x.val]? = some (u,v)
      rwa [hc]
    have e0 := hh 0 a b rfl
    have e1 := hh 1 b c rfl
    have e2 := hh 2 c d rfl
    have e3 := hh 3 d e rfl
    have e4 := hh 4 e f rfl
    have e5 := hh 5 f a rfl
    have equiv : RingEquiv [a,b,c,d,e,f] (ring i.val) := hc.symm ▸ ringEquiv_refl _
    change ((ring (next 0)).length=6 ∧ (ring (next 1)).length=6 ∧
            (ring (next 3)).length=6 ∧ (ring (next 4)).length=6) ∨
           ((ring (next 1)).length=6 ∧ (ring (next 2)).length=6 ∧
            (ring (next 4)).length=6 ∧ (ring (next 5)).length=6) ∨
           ((ring (next 2)).length=6 ∧ (ring (next 3)).length=6 ∧
            (ring (next 5)).length=6 ∧ (ring (next 0)).length=6) at pat
    rcases pat with ⟨l0,l1,l3,l4⟩ | ⟨l1,l2,l4,l5⟩ | ⟨l2,l3,l5,l0⟩
    · exact matched_corner G hd ring i.val (next 0) (next 1) (next 3) (next 4)
        b c d e f a ((ring_shift_one a b c d e f).trans equiv) h
        (hn 0) (hn 1) (hn 3) (hn 4) e0.symm e1 e3 e4 l0 l1 l3 l4
    · exact matched_corner G hd ring i.val (next 1) (next 2) (next 4) (next 5)
        c d e f a b ((ring_shift_two a b c d e f).trans equiv) h
        (hn 1) (hn 2) (hn 4) (hn 5) e1.symm e2 e4 e5 l1 l2 l4 l5
    · exact matched_corner G hd ring i.val (next 5) (next 0) (next 2) (next 3)
        a b c d e f equiv h (hn 5) (hn 0) (hn 2) (hn 3)
        e5.symm e0 e2 e3 l5 l0 l2 l3
  · exact .inr dens

def sidePair (ring : I→List V) (s : HexDensity.Side (fun i => (ring i).length)) :=
  (rawPairs (ring s.1))[s.2.val]?

def samePhysicalSide (ring : I→List V)
    (s t : HexDensity.Side (fun i => (ring i).length)) : Prop :=
  ∃ a b, sidePair ring s = some (a,b) ∧
    (sidePair ring t = some (a,b) ∨ sidePair ring t = some (b,a))

theorem physicalSide_symm (ring : I→List V)
    {s t : HexDensity.Side (fun i => (ring i).length)}
    (h : samePhysicalSide ring s t) : samePhysicalSide ring t s := by
  obtain ⟨a,b,h1,h2 | h2⟩ := h
  · exact ⟨a,b,h2,.inl h1⟩
  · exact ⟨b,a,h2,.inr h1⟩

theorem one_hex_occurrence (ring : I→List V)
    {s t : HexDensity.Side (fun i => (ring i).length)}
    (hs : (ring s.1).length=6) (hn : (ring s.1).Nodup)
    (hface : t.1=s.1) (h : samePhysicalSide ring s t) : t=s := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  change j=i at hface
  subst j
  obtain ⟨a,b,c,d,e,f,hr⟩ := length_six_form (ring i) hs
  have nn : [a,b,c,d,e,f].Nodup := hr ▸ hn
  change (ring i).length=6 at hs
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

theorem cycle_or_density_from_two_sides (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    [Fintype I] (ring : I→List V) (h : HexIncidence G.Adj ring)
    (two : ∀ s, ∃ t, (t ≠ s ∧ samePhysicalSide ring s t) ∧
       ∀ q, (q ≠ s ∧ samePhysicalSide ring s q) → q=t) :
    letI := Classical.decEq I
    (∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (c.length=4 ∨ c.length=8 ∨ c.length=16)) ∨
    2 * Fintype.card (HexDensity.Good (fun i => (ring i).length)) ≤
      ∑ j : HexDensity.Bad (fun i => (ring i).length), (ring j.val).length := by
  classical
  obtain ⟨m,hm,hpair⟩ := HexDensity.involution_of_two_sides (samePhysicalSide ring)
    (physicalSide_symm ring) two
  apply cycle_or_density G hd ring h m hm
  · intro s hlen he
    exact (hpair s).1 (one_hex_occurrence ring hlen (h.simple _ hlen) he (hpair s).2)
  · intro s a b hs
    obtain ⟨p,q,hsp,htp⟩ := (hpair s).2
    change sidePair ring s = some (a,b) at hs
    rw [hs] at hsp
    cases hsp
    rcases htp with htp|htp
    · exact .inl (List.mem_of_getElem? htp)
    · exact .inr (List.mem_of_getElem? htp)

#print axioms one_hex_occurrence
#print axioms cycle_or_density_from_two_sides
#print axioms matched_neighbors_distinct
#print axioms matched_corner
#print axioms cycle_or_density
end ChartGates
