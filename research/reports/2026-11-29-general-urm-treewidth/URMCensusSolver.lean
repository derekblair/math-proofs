import URMProfileCensus

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth URMChoice Finset
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {G : SimpleGraph V} {td : NiceTD V} {a : Input V}

/-- Each history has at least one position in the unsigned census.
Cancellation of other histories at the same weight is irrelevant. -/
theorem census_position (h : td.RootValid G t) (a : Input V)
    {p} (hp : p ∈ expanded a t td) :
    ∃ d g : ℕ, (d,g) ∈ census a t td p.2.1 ∧
      ∃ i : ℕ, p.2.2 = (-1 : Poly)^i * (-Polynomial.X)^d := by
  rw [expanded,← (Bundle.expansion (Polynomial.X : Poly) (instructions a t td)).2] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have good := (root_profiles h a q hq).1
  obtain ⟨l,hl⟩ := Bundle.present good
  obtain ⟨i,unit⟩ := good.2
  refine ⟨q.degree,l.length,?_,i,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨q,hq,?_⟩
    change (q.degree,l.length) ∈ (if q.weight = q.weight then
      q.levels.map (fun l => (q.degree,l.length)) else [])
    rw [if_pos rfl]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  · simp [Bundle.read,unit]

theorem reference_position (h : td.RootValid G t) {w : ℤ} {d g : ℕ}
    (mem : (d,g) ∈ reference td G a w) :
    ∃ M, M ∈ candidatesAt G a w ∧ M.card = d ∧
      ∃ r, Graph.Agrees M r ∧ Graph.Pass G M r := by
  obtain ⟨M,hM,hν⟩ := List.mem_flatMap.mp mem
  obtain ⟨ν,hν,eq⟩ := List.mem_map.mp hν
  have member := Finset.mem_toList.mp hM
  have matched : IsMatching G M := (mem_filter.mp (mem_filter.mp member).1).2.1
  obtain ⟨agree,full⟩ := (mem_filter.mp (Finset.mem_toList.mp hν)).2
  exact ⟨M,member,(Prod.mk.inj eq).1,Graph.ranks ν,agree,
    (Graph.pass_iff matched agree).mpr ((Graph.full_iff h matched agree).mp full)⟩

/-- At the empty root only the cardinality and weight of a matching
are observed by Selection. This does not identify its private edges
with decisions along a particular derivation of the same list entry. -/
theorem witnessed_of_inclusion (h : td.RootValid G t)
    (inc : ∀ w, ∀ x ∈ census a t td w, x ∈ reference td G a w) : Witnessed a t td G := by
  intro p hp
  obtain ⟨d,g,mem,i,eq⟩ := census_position h a hp
  obtain ⟨M,hm,deg,r,agree,pass⟩ := reference_position h (inc _ _ mem)
  obtain ⟨old,req,allow⟩ := mem_filter.mp hm
  obtain ⟨_,matched,weight⟩ := mem_filter.mp old
  refine ⟨M,r,⟨matched,?_,allow,fun _ _ he => req he,?_,weight.symm,i,?_⟩,agree,pass⟩
  · intro e he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact matched.1 e he
  · obtain ⟨N,sel⟩ := history_selection a (Polynomial.X : Poly) h.1 _ (root_fits h) p hp
    have bits := sel.bits
    rw [h.2.1] at bits ⊢
    simpa [Covers] using bits
  · rw [deg]
    exact eq

theorem witnessed_of_census (h : td.RootValid G t) (same : SameCensus a t td G) :
    Witnessed a t td G :=
  witnessed_of_inclusion h (fun w _ => (same w).mem_iff.mp)

/-- Only the unsigned comparison is assumed beyond validity and
graph-edge requirements. This is a conditional solver theorem. -/
theorem solve_of_census (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) (same : SameCensus a t td G) :
    let ans := solve (Polynomial.X : Poly) (instructions a t td)
    (ans = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, ans = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.coeff i = (((uniqueAt G a v.1).filter (fun M => M.card = i)).card : ℤ) :=
  solve_of_cells h req (witnessed_of_census h same) (balanced_of_census h same)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.census_position
#print axioms URMForestLift.Reduction.Summary.Bits.Program.reference_position
#print axioms URMForestLift.Reduction.Summary.Bits.Program.witnessed_of_inclusion
#print axioms URMForestLift.Reduction.Summary.Bits.Program.witnessed_of_census
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_of_census
