import URMLevelDense

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth Cut.Census
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)} {a : Input V}

/-- Labelling the positions before projecting to lengths rules out
both missing orders and duplicate orders with the same bitmap. -/
theorem labelled_root (h : td.RootValid G t) (hm : IsMatching G M) (w : Sym2 V → ℤ) :
    ∃ ds : List (Point (t+1) × Ranks V),
      (ds.map Prod.fst).Perm (points (fixedRuns td t w M)) ∧
      (ds.map fun i => dense M i.2).Perm (Graph.cells td M).toList ∧
      (∀ i ∈ ds, (dense M i.2).numLevels.val = i.1.2.length) ∧
      ∀ i ∈ ds, Frame M td (fun _ => (0 : Fin (t+1))) i.1 (Graph.ranks (dense M i.2)) := by
  obtain ⟨ds,perm,sep,good,cover⟩ := guided_book hm h.1 (NiceTD.ctxValid_root h)
    (by rw [h.2.2]; exact Set.subset_union_left) _ (root_fits h) w
  rw [guided_root h hm w] at perm
  rw [ground_root h hm] at sep cover
  have cell := fun i hi => (good i hi).cell h hm (root_fits h)
  have normalized (i) (hi : i ∈ ds) :
      Frame M td (fun _ => (0 : Fin (t+1))) i.1 (Graph.ranks (dense M i.2)) := by
    apply (good i hi).relabel h.1 (root_fits h)
    rw [ground_root h hm]
    exact dense_same M i.2
  refine ⟨ds,perm,?_,fun i hi => (cell i hi).2,normalized⟩
  have nd : (ds.map fun i => dense M i.2).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine sep.imp ?_
    intro i j ne eq
    have same := dense_same M i.2
    rw [eq] at same
    exact ne (same.trans (dense_same M j.2).symm)
  apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
  intro ν
  rw [mem_toList]
  constructor
  · intro mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact (cell _ hi).1
  · intro mem
    obtain ⟨agree,full⟩ := (mem_filter.mp mem).2
    obtain ⟨i,hi,eq⟩ := cover (Graph.ranks ν) ((Graph.full_iff h hm agree).mp full)
    exact List.mem_map.mpr ⟨i,hi,dense_unique ((dense_same M i.2).symm.trans eq)⟩

theorem exact_levels (h : td.RootValid G t) (hm : IsMatching G M) : ExactLevels td t M := by
  let w := fun _ : Sym2 V => (0 : ℤ)
  obtain ⟨ds,left,right,sizes,_⟩ := labelled_root h hm w
  let count := fun x : Point (t+1) => x.2.length
  have l := left.symm.map count
  have r := right.map (fun ν => ν.numLevels.val)
  have read : (points (fixedRuns td t w M)).map count = lengths (fixedRuns td t w M) := by
    simp only [points,count,Blocks.mapped,List.map_map,Function.comp_def,lengths]
  rw [read,List.map_map] at l
  rw [List.map_map] at r
  have eq : ds.map (fun i => (dense M i.2).numLevels.val) =
      ds.map (fun i => i.1.2.length) := List.map_congr_left sizes
  simp only [Function.comp_def,eq] at r
  rw [ExactLevels,← objective_free h hm w]
  exact l.trans r

theorem numbered_census (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) : SameCensus a t td G :=
  guided_census h req (fun _ hn => exact_levels h (masked_mem.mp hn).1)

theorem numbered_balance (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) : Balanced a t td G :=
  balanced_of_census h (numbered_census h req)

/-- Coefficients by size among *all* optima, including ties with
cancelling partial masses. Zero objective counts the entire family. -/
theorem solve_histogram (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    let ans := solve (Polynomial.X : Poly) (instructions a t td)
    (ans = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, ans = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.coeff i = (((uniqueAt G a v.1).filter (fun M => M.card = i)).card : ℤ) :=
  solve_of_census h req (numbered_census h req)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.labelled_root
#print axioms URMForestLift.Reduction.Summary.Bits.Program.exact_levels
#print axioms URMForestLift.Reduction.Summary.Bits.Program.numbered_census
#print axioms URMForestLift.Reduction.Summary.Bits.Program.numbered_balance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_histogram
