import URMCutComplete
import URMCutWitness

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth URMChoice
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)} {a : Input V}
    {R : Type} [CommRing R]

theorem forced_of_cert (h : td.RootValid G t) {ρ} (cert : IsRankCert G M ρ)
    (w : Sym2 V → ℤ) :
    ∃ p ∈ fixedRuns td t w M, ∃ φ, Cut.Rep M td (fun _ => (0 : Fin (t+1))) p.state.2.2 ρ φ := by
  obtain ⟨p,hp,_,_,rep⟩ := Cut.follow cert w h.1 (NiceTD.ctxValid_root h)
    (by rw [h.2.2]; exact Set.subset_union_left) _ (root_fits h)
  rw [guided_root h cert.1 w] at hp
  exact ⟨p,hp,rep⟩

theorem forced_nonempty_iff (h : td.RootValid G t) (hm : IsMatching G M)
    (w : Sym2 V → ℤ) :
    (∃ p, p ∈ fixedRuns td t w M) ↔ IsUniquelyRestricted G M := by
  rw [Graph.unique_iff hm]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨ρ,agree,pass,_⟩ := forced_pass h hm (w := w) (p := p) hp
    exact ⟨ρ,agree,pass⟩
  · rintro ⟨ρ,agree,pass⟩
    obtain ⟨p,hp,_⟩ := forced_of_cert h ((Graph.pass_iff hm agree).mp pass) w
    exact ⟨p,hp⟩

/-- Compare supports before any sums or maxima. Reading a bundle
preserves its integer score even over the zero ring. -/
theorem attainable_iff (X : R) (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) (w : ℤ) :
    (∃ p ∈ histories (compile X (instructions a t td)), p.2.1 = w) ↔
      (uniqueAt G a w).Nonempty := by
  rw [← (Bundle.expansion X _).2]
  constructor
  · rintro ⟨p,hp,score⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨N,hn,run⟩ := List.mem_flatMap.mp ((partition_runs h req).mem_iff.mp hq)
    obtain ⟨hm,lo,hi⟩ := masked_mem.mp (mem_toList.mp hn)
    have eq := (forced_root h hm (w := a.weight) (p := q) run).1
    have good := (forced_nonempty_iff h hm a.weight).mp ⟨q,run⟩
    exact ⟨N,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,hm,eq.symm.trans score⟩,lo,hi⟩,good⟩⟩
  · rintro ⟨N,hn⟩
    obtain ⟨cand,good⟩ := mem_filter.mp hn
    obtain ⟨obj,lo,hi⟩ := mem_filter.mp cand
    obtain ⟨_,hm,eq⟩ := mem_filter.mp obj
    obtain ⟨q,run⟩ := (forced_nonempty_iff h hm a.weight).mpr good
    have hq : q ∈ Bundle.expand (instructions a t td) := (partition_runs h req).mem_iff.mpr (List.mem_flatMap.mpr
      ⟨N,mem_toList.mpr (masked_mem.mpr ⟨hm,lo,hi⟩),run⟩)
    exact ⟨Bundle.read X q,List.mem_map.mpr ⟨q,hq,rfl⟩,
      (forced_root h hm (w := a.weight) (p := q) run).1.trans eq⟩

/-- The actual evaluator returns the optimum on a valid supplied
decomposition. The coefficient component needs a separate census. -/
theorem solve_optimal (X : R) (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    let ans := solve X (instructions a t td)
    (ans = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, ans = some v →
      (uniqueAt G a v.1).Nonempty ∧ ∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1 := by
  intro ans
  obtain ⟨empty,present⟩ := solve_all a X h
  constructor
  · refine empty.trans ?_
    change histories (compile X (instructions a t td)) = [] ↔ _
    constructor
    · intro nil w hw
      obtain ⟨p,hp,_⟩ := (attainable_iff X h req w).mpr hw
      simp [nil] at hp
    · intro noneAt
      cases eq : histories (compile X (instructions a t td)) with
      | nil => rfl
      | cons p ps =>
        exact (noneAt p.2.1 ((attainable_iff X h req _).mp ⟨p,by simp [eq],rfl⟩)).elim
  · intro v hv
    obtain ⟨seen,bound,_⟩ := present v hv
    refine ⟨(attainable_iff X h req _).mp seen,?_⟩
    intro w hw
    obtain ⟨q,hq,eq⟩ := (attainable_iff X h req w).mpr hw
    exact eq ▸ bound q hq

/-- An unsuccessful matching has the correct census for free. -/
theorem exact_of_rejected (h : td.RootValid G t) (hm : IsMatching G M)
    (bad : ¬ IsUniquelyRestricted G M) : ExactLevels td t M := by
  have nil : fixedRuns td t (fun _ => 0) M = [] := by
    cases eq : fixedRuns td t (fun _ => 0) M with
    | nil => rfl
    | cons p ps =>
      exact (bad ((forced_nonempty_iff h hm (fun _ => 0)).mp ⟨p,by simp [eq]⟩)).elim
  have empty : Graph.cells td M = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun hit => bad ((Graph.cells_nonempty h hm).mp hit))
  rw [ExactLevels,← objective_free h hm (fun _ => 0),nil,orderLengths,empty]
  simp [lengths]

theorem census_of_successes (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (hit : ∀ M ∈ maskedFamily G a, IsUniquelyRestricted G M → ExactLevels td t M) :
    SameCensus a t td G := by
  apply guided_census h req
  intro N hn
  by_cases good : IsUniquelyRestricted G N
  · exact hit N hn good
  · exact exact_of_rejected h (masked_mem.mp hn).1 good

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_of_cert
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_nonempty_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.attainable_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_optimal
#print axioms URMForestLift.Reduction.Summary.Bits.Program.exact_of_rejected
#print axioms URMForestLift.Reduction.Summary.Bits.Program.census_of_successes
