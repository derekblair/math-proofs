import URMEraseWeights

namespace URMForestLift.Reduction.Summary.Bits.Program
open scoped Classical
open Finset URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} {a : Input V} {M : Finset (Sym2 V)}

/-- The residual comparison is independent of both masks and the objective. -/
def ExactLevels (td : NiceTD V) (t : ℕ) (M : Finset (Sym2 V)) :=
  (guidedLengths td t M).Perm (orderLengths td M)

theorem guided_census (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (exactM : ∀ M ∈ maskedFamily G a, ExactLevels td t M) : SameCensus a t td G := by
  apply census_of_lengths h req
  intro N hn
  rw [objective_free h (masked_mem.mp hn).1]
  exact exactM N hn

/-- Necessity at zero objective, with both masks fixed to one matching. -/
theorem exact_of_census (h : td.RootValid G t) (hm : IsMatching G M)
    (same : SameCensus (fixedInput (fun _ => 0) M) t td G) : ExactLevels td t M := by
  let a := fixedInput (fun _ => 0) M
  have req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he => hm.1 _ he
  have one : candidatesAt G a 0 = {M} := by
    ext N
    rw [mem_singleton]
    constructor
    · intro hn
      obtain ⟨_,lo,hi⟩ := mem_filter.mp hn
      exact Subset.antisymm hi lo
    · intro eq
      subst N
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hm,by simp [a,fixedInput,signedWeight]⟩,
        Finset.Subset.refl _,Finset.Subset.refl _⟩
  have comp := (census_by_matching h req 0).symm.trans (same 0)
  change List.Perm _ (reference td G a 0) at comp
  rw [reference,one] at comp
  have projected := comp.map Prod.snd
  unfold ExactLevels
  rw [← objective_free h hm a.weight]
  simpa [orderLengths,List.map_map,Function.comp_def] using projected

theorem all_censuses_iff (h : td.RootValid G t) :
    (∀ a : Input V, (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet → SameCensus a t td G) ↔
    ∀ M, IsMatching G M → ExactLevels td t M := by
  constructor
  · intro N M hm
    exact exact_of_census h hm (N (fixedInput (fun _ => 0) M) (fun _ he => hm.1 _ he))
  · intro step a req
    exact guided_census h req (fun N hn => step N (masked_mem.mp hn).1)

/-- A profile within the forced program supplies a successful full order
of the very same matching, including witnesses at all original pieces. -/
theorem forced_order (h : td.RootValid G t) (hm : IsMatching G M)
    (exactM : ExactLevels td t M) {w : Sym2 V → ℤ} {p : Bundle (t+1)}
    (hp : p ∈ fixedRuns td t w M) {u} (hu : u ∈ p.levels) :
    ∃ ν ∈ Graph.cells td M, ν.numLevels.val = u.length ∧
      Graph.Agrees M (Graph.ranks ν) ∧ ∀ c ∈ Graph.nodes td, Graph.Full M (Graph.ranks ν) c := by
  have pos : u.length ∈ guidedLengths td t M := by
    rw [← objective_free h hm w]
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨u,hu,rfl⟩⟩
  unfold ExactLevels at exactM
  obtain ⟨ν,mem,eq⟩ := List.mem_map.mp (exactM.mem_iff.mp pos)
  have cell := mem_toList.mp mem
  exact ⟨ν,cell,eq,(mem_filter.mp cell).2⟩

/-- Preserve membership in a program with the private edge decisions
forced. No correspondence between different orders of equal length
is asserted. -/
theorem forced_witnessed (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (exactM : ∀ M ∈ maskedFamily G a, ExactLevels td t M)
    {p} (hp : p ∈ expanded a t td) :
    ∃ M ∈ maskedFamily G a, p ∈ expanded (fixedInput a.weight M) t td ∧
      Selection G a Polynomial.X td (fun _ => 0) p M ∧
      ∃ ρ, Graph.Agrees M ρ ∧ Graph.Pass G M ρ ∧ ∀ c ∈ Graph.nodes td, Graph.Full M ρ c := by
  obtain ⟨N,hn,mem,sel⟩ := history_forced h req hp
  refine ⟨N,hn,mem,sel,?_⟩
  rw [expanded,← (Bundle.expansion (Polynomial.X : Poly) _).2] at mem
  obtain ⟨q,hq,_⟩ := List.mem_map.mp mem
  obtain ⟨u,hu⟩ := Bundle.present (root_profiles h (fixedInput a.weight N) q hq).1
  obtain ⟨ν,_,_,agree,full⟩ := forced_order h sel.matched (exactM _ hn)
    (w := a.weight) hq hu
  exact ⟨Graph.ranks ν,agree,(Graph.pass_iff sel.matched agree).mpr
    ((Graph.full_iff h sel.matched agree).mp full),full⟩

theorem solve_guided (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (exactM : ∀ M ∈ maskedFamily G a, ExactLevels td t M) :
    let ans := solve (Polynomial.X : Poly) (instructions a t td)
    (ans = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, ans = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.coeff i = (((uniqueAt G a v.1).filter (fun M => M.card = i)).card : ℤ) :=
  solve_of_census h req (guided_census h req exactM)

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.guided_census
#print axioms URMForestLift.Reduction.Summary.Bits.Program.exact_of_census
#print axioms URMForestLift.Reduction.Summary.Bits.Program.all_censuses_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_order
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_witnessed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_guided
