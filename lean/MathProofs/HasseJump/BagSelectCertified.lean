import MathProofs.HasseJump.BagSelectGlobal
import MathProofs.HasseJump.BagSelectRecovery

/-! # Exact recovery from selective proposals

An optimal tree passing all the separation tests exists independently of
the layouts, the vertex order and the offers. Thus the same witness works
even for the intersection of lists built from different layouts.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Patch Detour.Select
open Transfer.Traversal (Solution solutionBit)

variable {P : Poset} {b k : ℕ} {L : Finset (Detour.Area P.code.N)}
  {vs : List (Fin P.code.N)} {offer : ℕ → Source P.code.N}

theorem linked_compatible (width : treewidth (HasseAdj P.code.rel) ≤ k) :
    Compatible P k (Linked (graph P)) := by
  obtain ⟨g,link,all,edges,small⟩ := Fatness.from_treewidth
    (fun x y => (graph_iff P x y).mp) (treewidth_attained _)
  have seed : Fatness.Feasible (graph P) k g :=
    ⟨link,all,edges,fun U h => (small U h).trans (Nat.succ_le_succ width)⟩
  obtain ⟨h,⟨hl,ha,he,hs⟩,good⟩ := Fatness.all_openLinked (graph_sym P) ⟨g,seed⟩
  exact compatible_of_guide hl ha he hs (fun W m => (good W m).linked)

theorem layout_decides (tree : Layout (graph P) b L univ)
    (nd : vs.Nodup) (all : vs.toFinset = univ) :
    accepts P (panel P vs k (offers L b k)) k = true ↔ treewidth (HasseAdj P.code.rel) ≤ k :=
  layout_iff tree linked_compatible nd all

/-- A finite collection of valid layouts can prune one another's proposals. -/
def common {n : ℕ} (F : Source n) (layouts : Finset (ℕ × Finset (Detour.Area n)))
    (k : ℕ) : Source n := fun U =>
  (F U).filter fun S => ∀ z ∈ layouts, S ∈ offers z.2 z.1 k U

theorem common_supplies {n : ℕ} {G : Fin n → Fin n → Bool}
    {F : Source n} {layouts : Finset (ℕ × Finset (Detour.Area n))} {U : Detour.Area n}
    (base : Supplies G k F (Linked G) U) (valid : ∀ z ∈ layouts, Layout G z.1 z.2 univ) :
    Supplies G k (common F layouts k) (Linked G) U := by
  intro S m size good
  exact mem_filter.mpr ⟨base S m size good,fun z hz => offers_mem U ((valid z hz).near good) size⟩

/-- The two numerical optima, valid witnesses and the exact tape length. -/
def Both (P : Poset) (s : Solution) : Prop :=
  solutionBit P s = true ∧ (∀ a, solutionBit P a = true →
    s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1) ∧ s.2.2.2.length = 2*P.code.N+1

theorem selective_both (nd : vs.Nodup) (all : vs.toFinset = univ)
    (ok : Along (Supplies (graph P) (treewidth (HasseAdj P.code.rel))
      (offer (treewidth (HasseAdj P.code.rel))) (Linked (graph P))) vs) :
    Both P (recover P vs offer) := by
  obtain ⟨yes,len⟩ := selected_joint (offer := offer) (linked_down _) (linked_empty _)
    (linked_compatible (P := P) le_rfl) nd all ok rfl Incidence.Coded.Review.exhaustive_ok
  obtain ⟨pass,best⟩ := (Incidence.Coded.Review.dominates_iff P _
    Incidence.Coded.Review.exhaustive_ok).mp yes
  exact ⟨pass,best,len⟩

theorem layout_both (tree : Layout (graph P) b L univ) (nd : vs.Nodup) (all : vs.toFinset = univ) :
    Both P (recover P vs (offers L b)) :=
  selective_both (offer := offers L b) nd all (tree.supplies _ _)

theorem common_both (tree : Layout (graph P) b L univ)
    {layouts : Finset (ℕ × Finset (Detour.Area P.code.N))}
    (valid : ∀ z ∈ layouts, Layout (graph P) z.1 z.2 univ)
    (nd : vs.Nodup) (all : vs.toFinset = univ) :
    Both P (recover P vs (fun i => common (offers L b i) layouts i)) := by
  apply selective_both nd all
  exact (tree.supplies _ _).imp fun _ h => common_supplies h valid

theorem counted_both (tree : Layout (graph P) b L univ) (nd : vs.Nodup) (all : vs.toFinset = univ)
    (check : Along (Counted (graph P) (treewidth (HasseAdj P.code.rel))
      (offer (treewidth (HasseAdj P.code.rel))) (nearBit L b)) vs) :
    Both P (recover P vs offer) :=
  selective_both (offer := offer) nd all (check.imp fun _ h => tree.counted (graph_sym P) h)

end HasseJump.Frontier.Exact.Corridor
