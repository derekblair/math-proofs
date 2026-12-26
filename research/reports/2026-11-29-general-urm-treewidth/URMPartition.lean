import URMMaskFamily

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {td : NiceTD V} {G : SimpleGraph V} {a : Input V}

def fixedRuns (td : NiceTD V) (t : ℕ) (w : Sym2 V → ℤ) (M : Finset (Sym2 V)) :=
  Bundle.expand (instructions (fixedInput w M) t td)

theorem partition_along (h : td.RootValid G t) (es : List (Sym2 V))
    (req : a.required ⊆ td.introEdges)
    (inside : ∀ e ∈ es, e ∈ td.introEdges)
    (cover : ∀ e ∈ td.introEdges, e ∈ a.allowed → e ∈ a.required ∨ e ∈ es) :
    (Bundle.expand (instructions a t td)).Perm
      ((maskedFamily G a).toList.flatMap (fixedRuns td t a.weight)) := by
  induction es generalizing a with
  | nil =>
    exact forced_family h req (fun i hi ok => (cover i hi ok).resolve_right (by simp))
  | cons e es ih =>
    have he := inside e (by simp)
    have tail : ∀ i ∈ es, i ∈ td.introEdges :=
      fun i hi => inside i (List.mem_cons_of_mem _ hi)
    have no := ih (a := banEdge a e) req tail (by
      intro i hi ok
      obtain ⟨ne,allow⟩ := mem_erase.mp ok
      exact (cover i hi allow).imp_right fun k => (List.mem_cons.mp k).resolve_left ne)
    have yes := ih (a := requireEdge a e) (insert_subset he req) tail (by
      intro i hi ok
      rcases cover i hi ok with need|mem
      · exact .inl (mem_insert_of_mem need)
      · rcases List.mem_cons.mp mem with eq|later
        · exact .inl (mem_insert.mpr (.inl eq))
        · exact .inr later)
    have split := split_expansion a h.1 he (fun _ => 0)
    have indexed := Blocks.through (masked_split G a e) (fixedRuns td t a.weight)
    exact (split.trans (no.append yes)).trans indexed.symm

/-- Disintegrate histories by *actual edge decisions*. The expansion on
the right forces every selected edge and forbids every other selection.
It still scans unselected active edges. No weight test or cancellation
has been used. Equal bundles keep all their list positions. -/
theorem partition_runs (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    (Bundle.expand (instructions a t td)).Perm
      ((maskedFamily G a).toList.flatMap (fixedRuns td t a.weight)) := by
  apply partition_along h td.introEdges.toList
  · intro e he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact req he
  · exact fun _ he => mem_toList.mp he
  · exact fun _ he _ => .inr (mem_toList.mpr he)

/-- The original program and the forced programs agree even after
reading every signed history, before any grouping by weight or size. -/
theorem partition_histories (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    (expanded a t td).Perm ((maskedFamily G a).toList.flatMap fun M =>
      expanded (fixedInput a.weight M) t td) := by
  have p := (partition_runs h req).map (Bundle.read (Polynomial.X : Poly))
  simp only [List.map_flatMap,fixedRuns,(Bundle.expansion (Polynomial.X : Poly) _).2] at p
  exact p

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.partition_along
#print axioms URMForestLift.Reduction.Summary.Bits.Program.partition_runs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.partition_histories
