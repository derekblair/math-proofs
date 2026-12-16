namespace ChartGates
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]
abbrev Wedge (V : Type u) := (V×V)×V
def incoming (w : Wedge V) : V×V := (w.1.2,w.1.1)

theorem raw_six_incoming (p : List V) (h : p.length=6) :
  (rawWedges p).map incoming = rawPairs p := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := length_six_form p h
  rfl

theorem face_incoming_tape (P : List (List V)) (hl : ∀ p∈P, p.length=6) :
  (P.flatMap rawWedges).map incoming = P.flatMap rawPairs := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [List.flatMap_cons,List.map_append]
    rw [raw_six_incoming p (hl p (by simp)),ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]

theorem pairwise_map_with_mem {A B : Type u} (L : List A) (f : A→B)
    (S : A→A→Prop) (h : (L.map f).Nodup)
    (hs : ∀ a∈L, ∀ b∈L, f a≠f b → S a b) :
    L.Pairwise S := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a L ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih h.2 (fun x hx y hy he => hs x (List.mem_cons_of_mem _ hx)
              y (List.mem_cons_of_mem _ hy) he)⟩
    intro b hb
    apply hs a (by simp) b (List.mem_cons_of_mem _ hb)
    intro he
    apply h.1
    exact List.mem_map.mpr ⟨b,hb,he.symm⟩

theorem disk_wedges_from_darts (P : List (List V))
    (hl : ∀ p∈P, p.length=6)
    (hn : (P.flatMap rawPairs).Nodup)
    (turn : V→V→V)
    (ht : ∀ w∈P.flatMap rawWedges, turn w.1.1 w.1.2=w.2)
    (hn2 : ∀ c x y, turn c x=y → turn c y=x → False) :
    (P.flatMap rawWedges).Pairwise (fun a b => ¬ WedgeConflict a b) := by
  refine pairwise_map_with_mem _ incoming _ ?_ ?_
  · rw [face_incoming_tape P hl]
    exact hn
  · intro a ha b hb hne hc
    rcases a with ⟨⟨c,x⟩,y⟩
    rcases b with ⟨⟨d,z⟩,w⟩
    have hc₀ : c=d := hc.1
    subst d
    rcases hc.2 with hh | hh
    · have hx : x=z := hh.1
      exact hne (by simp [incoming,hx])
    · have hx : x=w := hh.1
      have hy : y=z := hh.2
      subst w
      subst z
      exact hn2 c x y (ht _ ha) (ht _ hb)

theorem nodup_two_types (p : List V) (x y : V)
    (hn : p.Nodup) (ht : ∀ z∈p,z=x∨z=y) : p.length≤2 := by
  rcases p with _ | ⟨a,p⟩
  · change 0 ≤ 2
    decide
  rcases p with _ | ⟨b,p⟩
  · change 1 ≤ 2
    decide
  rcases p with _ | ⟨c,p⟩
  · change 2 ≤ 2
    decide
  have hₐ := ht a (by simp)
  have hᵦ := ht b (by simp)
  have hcval := ht c (by simp)
  have ab : a≠b := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
  have ac : a≠c := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
  have bc : b≠c := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h])
  exfalso
  rcases hₐ with ha|ha <;> rcases hᵦ with hb|hb <;> rcases hcval with hc|hc
  all_goals first | exact ab (ha.trans hb.symm) | exact ac (ha.trans hc.symm) |
    exact bc (hb.trans hc.symm)

theorem side_multiplicity_from_darts (P : List (List V))
    (hn : (P.flatMap rawPairs).Nodup) (a b : V) :
    ((P.flatMap rawPairs).filter (edgeMatch a b)).length≤2 := by
  apply nodup_two_types _ (a,b) (b,a)
  · exact filter_nodup_init _ _ hn
  · rintro ⟨x,y⟩ hx
    have he := (List.mem_filter.mp hx).2
    simp only [edgeMatch,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl

#print axioms disk_wedges_from_darts
#print axioms side_multiplicity_from_darts
end ChartGates
namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

/-- An orientable-style dart presentation: retain directed face rings and a
local turn rule. No claim is made here that these data realize a surface. -/
structure DirectedHexIncidence (R : V→V→Prop) (ring : I→List V)
    (turn : V→V→V) : Prop where
  simple : ∀ i, (ring i).length=6 → (ring i).Nodup
  oppositeSide : ∀ i a b, (ring i).length=6 → Touch (ring i) a b →
    ∃ j, j≠i ∧ Touch (ring j) a b
  proper : ∀ i j, i≠j → (ring i).length=6 → (ring j).length=6 →
    ProperFaces (ring i) (ring j)
  directedDarts : ∀ ids : List I, ids.Nodup → (∀ i∈ids,(ring i).length=6) →
    ((ids.map ring).flatMap rawPairs).Nodup
  turnRule : ∀ i, ∀ w∈rawWedges (ring i), turn w.1.1 w.1.2=w.2
  noReverse : ∀ c x y, turn c x=y → turn c y=x → False
  adjacency : ∀ i a b, (a,b)∈rawPairs (ring i) → R a b

theorem DirectedHexIncidence.toHex {R : V→V→Prop} {ring : I→List V} {turn : V→V→V}
    (h : DirectedHexIncidence R ring turn) : HexIncidence R ring := by
  refine ⟨h.simple,h.oppositeSide,h.proper,?_,?_,h.adjacency⟩
  · intro ids hn hl
    apply disk_wedges_from_darts (ids.map ring) _ (h.directedDarts ids hn hl) turn _ h.noReverse
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact hl i hi
    · intro w hw
      obtain ⟨p,hp,hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact h.turnRule i w hw
  · intro ids hn hl a b
    exact side_multiplicity_from_darts (ids.map ring) (h.directedDarts ids hn hl) a b

#print axioms DirectedHexIncidence.toHex
end ChartGates
