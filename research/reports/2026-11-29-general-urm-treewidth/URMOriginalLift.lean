import URMNumberedLift
import URMSubtreeWitness

namespace URMForestLift.Reduction.Graph
open Finset URMTreewidth Piece Numbering Summary.Bits
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {t : ℕ} {td l d : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ}

def inputsAt (M : Finset (Sym2 V)) (td : NiceTD V) :=
  live td.introEdges (satVerts M)

def ground (M : Finset (Sym2 V)) (td : NiceTD V) := td.allVerts ∩ satVerts M
def boundary (M : Finset (Sym2 V)) (td : NiceTD V) := td.bag ∩ satVerts M

theorem inputs_inside (h : td.SubtreeValid G t) (e : Sym2 V) (he : e ∈ inputsAt M td) :
    (ends e).1 ∈ ground M td ∧ (ends e).2 ∈ ground M td := by
  have pairMem : s((ends e).1,(ends e).2) ∈ td.introEdges := by rw [pair]; exact he.1
  obtain ⟨x,y⟩ := NiceTD.endpoints_mem_allVerts h pairMem
  exact ⟨mem_inter.mpr ⟨x,he.2.1⟩,mem_inter.mpr ⟨y,he.2.2⟩⟩

variable [LinearOrder (Sym2 V)]

/-- An uncompressed safe forest with an actual trace to a child summary.
The terminal set and the ambient names are original graph vertices. -/
structure Source (M : Finset (Sym2 V)) (ρ : V → ℚ) (td : NiceTD V) where
  g : Tree (Sym2 V) V
  vertices : g.vertices = ground M td
  pairs : g.ends = ends
  run : On g.ends (data M ρ).weight (inputsAt M td) (fun e => e ∈ g.edges)
  safe : Preserved (data M ρ).weight (inputsAt M td) (fun e => e ∈ g.edges)
  reduced : Compression (data M ρ).weight (boundary M td) g

/-- Recompress any safe parent run on original names. This asserts no
identification of the new trace with compression on a numbered row. -/
theorem source_of_run (h : td.SubtreeValid G t) {s : Sym2 V → Prop}
    (run : On ends (data M ρ).weight (inputsAt M td) s)
    (ok : Preserved (data M ρ).weight (inputsAt M td) s) :
    ∃ src : Source M ρ td, ∀ e, e ∈ src.g.edges ↔ s e := by
  classical
  let H := univ.filter s
  have enum (i) : i ∈ H ↔ s i := by simp [H]
  let g := run.toTree (ground M td) H enum (inputs_inside h)
  have sub : boundary M td ⊆ g.vertices :=
    fun _ hi => mem_inter.mpr ⟨NiceTD.bag_subset_allVerts td (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  have eq : (fun e => e ∈ g.edges) = s := funext fun e => propext (enum e)
  have full : On g.ends (data M ρ).weight (inputsAt M td) (fun e => e ∈ g.edges) := by
    rw [eq]
    exact run
  have safe : Preserved (data M ρ).weight (inputsAt M td) (fun e => e ∈ g.edges) := by
    rw [eq]
    exact ok
  exact ⟨⟨g,rfl,rfl,full,safe,compress _ _ g sub⟩,enum⟩

/-- No global rank certificate is assumed. Local survival plus matching,
agreement and the outside-edge condition supply the full piece witness. -/
theorem full_of_run (hm : IsMatching G M) (agree : Agrees M ρ)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (all : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    {s : Sym2 V → Prop} (run : On ends (data M ρ).weight (inputsAt M td) s)
    (ok : Preserved (data M ρ).weight (inputsAt M td) s) :
    Full M ρ td :=
  ⟨s,run,valid_of_safe hm agree ctx all ok⟩

variable {b n k m j : ℕ}

theorem join_original (h : (NiceTD.join l d).SubtreeValid G t)
    (L : Source M ρ l) (R : Source M ρ d)
    (x : Row b n m) (y : Row b k j) (code : ↥(RowJoin.orders x y))
    (view : Presentation (RowJoin.ends x y) (RowJoin.weights x y code)
      (splice L.reduced.tree R.reduced.tree.ends) (data M ρ).weight
      (↑L.reduced.tree.edges ∪ ↑R.reduced.tree.edges)) :
    ∃ s, On ends (data M ρ).weight (inputsAt M (.join l d)) s ∧
      (∀ i, s (view.name i).val ↔ decision (RowJoin.ends x y) (RowJoin.weights x y code) i) ∧
      ((RowJoin.combine x y code).isSome = true ↔
        Preserved (data M ρ).weight (inputsAt M (.join l d)) s) := by
  have sep (v) (hl : v ∈ L.g.vertices) (hr : v ∈ R.g.vertices) : v ∈ boundary M l := by
    rw [L.vertices,ground,mem_inter] at hl
    rw [R.vertices,ground,mem_inter] at hr
    exact mem_inter.mpr ⟨h.2.1 (mem_inter.mpr ⟨hl.1,hr.1⟩),hl.2⟩
  have dis : Disjoint (inputsAt M l) (inputsAt M d) :=
    Set.disjoint_left.mpr (fun _ hl hr => disjoint_left.mp h.2.2.1 hl.1 hr.1)
  have inside (i) (hi : i ∈ inputsAt M d) :
      (R.g.ends i).1 ∈ R.g.vertices ∧ (R.g.ends i).2 ∈ R.g.vertices := by
    rw [R.pairs,R.vertices]
    exact inputs_inside h.2.2.2.2 i hi
  have same : boundary M d = boundary M l := by simp only [boundary,h.1]
  have tr : Trace (data M ρ).weight (boundary M l) R.g R.reduced.log R.reduced.tree := by
    rw [← same]
    exact R.reduced.trace
  have union : inputsAt M (.join l d) = inputsAt M l ∪ inputsAt M d := by
    simp only [inputsAt,NiceTD.introEdges,coe_union,live,inducedUnion]
  rw [union]
  exact RowJoin.lift_run x y code L.reduced.trace tr L.run R.run dis sep inside
    (fun i _ => congrFun L.pairs.symm i) (fun i _ => congrFun R.pairs.symm i) L.safe R.safe view

theorem edge_original {u v : V} (h : (NiceTD.introE u v td).SubtreeValid G t)
    (L : Source M ρ td) (x : Row b n m) (i j : Fin b) (act : Edge.Active x i j)
    (hu : u ∈ satVerts M) (hv : v ∈ satVerts M)
    (view : Presentation (Edge.pairs x i j) (Edge.scores x i j (flag M s(u,v)))
      (splice L.reduced.tree ends) (data M ρ).weight (↑L.reduced.tree.edges ∪ {s(u,v)})) :
    ∃ s, On ends (data M ρ).weight (inputsAt M (.introE u v td)) s ∧
      (∀ a, s (view.name a).val ↔ decision (Edge.pairs x i j)
        (Edge.scores x i j (flag M s(u,v))) a) ∧
      ((Edge.branch x i j (flag M s(u,v))).isSome = true ↔
        Edge.Permitted x i j (flag M s(u,v)) ∧
        Preserved (data M ρ).weight (inputsAt M (.introE u v td)) s) := by
  have term : (ends s(u,v)).1 ∈ boundary M td ∧ (ends s(u,v)).2 ∈ boundary M td := by
    have a : u ∈ boundary M td := mem_inter.mpr ⟨h.2.1,hu⟩
    have b' : v ∈ boundary M td := mem_inter.mpr ⟨h.2.2.1,hv⟩
    rcases orientation u v with ⟨a₁,a₂⟩|⟨a₁,a₂⟩
    · rw [← a₁,← a₂]; exact ⟨a,b'⟩
    · rw [← a₁,← a₂]; exact ⟨b',a⟩
  have fresh : s(u,v) ∉ inputsAt M td := fun he => h.2.2.2.1 he.1
  have extra : inputsAt M (.introE u v td) = insert s(u,v) (inputsAt M td) := by
    simp only [inputsAt,NiceTD.introEdges,coe_insert,live]
    exact activeEdge ends _ _ _ ⟨(mem_inter.mp term.1).2,(mem_inter.mp term.2).2⟩
  rw [extra]
  exact Edge.lift_run x i j _ act L.reduced.trace L.run
    (fun e _ => congrFun L.pairs.symm e) L.safe fresh term view

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.inputs_inside
#print axioms URMForestLift.Reduction.Graph.source_of_run
#print axioms URMForestLift.Reduction.Graph.full_of_run
#print axioms URMForestLift.Reduction.Graph.join_original
#print axioms URMForestLift.Reduction.Graph.edge_original
