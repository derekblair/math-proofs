import URMCutSound

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)} {a : Input V}

/-- The same matching and ranks work on the original vertices at every
node. This argument requires no correspondence of profile positions. -/
theorem forced_pass (h : td.RootValid G t) (hm : IsMatching G M)
    {w : Sym2 V → ℤ} {p : Bundle (t+1)} (hp : p ∈ fixedRuns td t w M) :
    ∃ ρ, Graph.Agrees M ρ ∧ Graph.Pass G M ρ ∧ ∀ c ∈ Graph.nodes td, Graph.Full M ρ c := by
  rw [← guided_root h hm w] at hp
  obtain ⟨_,ρ,φ,rep⟩ := Cut.guided_realized hm h.1 (NiceTD.ctxValid_root h)
    (by rw [h.2.2]; exact Set.subset_union_left) (root_fits h) hp
  have agree : Graph.Agrees M ρ := by
    intro u v he
    apply rep.paired u v _ he
    change s(u,v) ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact hm.1 _ he
  have pass : Graph.Pass G M ρ := by
    unfold Graph.Pass
    rw [← h.2.2]
    obtain ⟨s,run⟩ := finite_run Graph.ends (Graph.data M ρ).weight (Graph.inputsAt M td)
    exact ⟨s,run,(Cut.original_safe M ρ td run).mp rep.safe⟩
  exact ⟨ρ,agree,pass,(Graph.full_iff h hm agree).mpr ((Graph.pass_iff hm agree).mp pass)⟩

theorem history_certificate (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {p} (hp : p ∈ expanded a t td) :
    ∃ M ∈ maskedFamily G a, p ∈ expanded (fixedInput a.weight M) t td ∧
      Selection G a Polynomial.X td (fun _ => 0) p M ∧
      ∃ ρ, Graph.Agrees M ρ ∧ Graph.Pass G M ρ ∧ ∀ c ∈ Graph.nodes td, Graph.Full M ρ c := by
  obtain ⟨N,hn,mem,sel⟩ := history_forced h req hp
  refine ⟨N,hn,mem,sel,?_⟩
  rw [expanded,← (Bundle.expansion (Polynomial.X : Poly) _).2] at mem
  obtain ⟨q,hq,_⟩ := List.mem_map.mp mem
  exact forced_pass h sel.matched (w := a.weight) (p := q) hq

theorem witnessed (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    Witnessed a t td G := by
  intro p hp
  obtain ⟨N,_,_,sel,ρ,agree,pass,_⟩ := history_certificate h req hp
  exact ⟨N,ρ,sel,agree,pass⟩

/-- Even zero signed mass at the returned key cannot create an
unattainable score. This does not use the counting identity. -/
theorem solve_attained (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {v} (hv : solve (Polynomial.X : Poly) (instructions a t td) = some v) :
    (uniqueAt G a v.1).Nonempty := by
  obtain ⟨⟨p,hp,score⟩,_⟩ := (solve_all a (Polynomial.X : Poly) h).2 v hv
  exact score ▸ score_sound h req (witnessed h req) hp

theorem solve_of_balance (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) (balance : Balanced a t td G) :
    let ans := solve (Polynomial.X : Poly) (instructions a t td)
    (ans = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, ans = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.coeff i = (((uniqueAt G a v.1).filter (fun M => M.card = i)).card : ℤ) :=
  solve_of_cells h req (witnessed h req) balance

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_pass
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_certificate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.witnessed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_attained
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_of_balance
