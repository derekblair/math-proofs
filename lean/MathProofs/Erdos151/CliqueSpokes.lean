import MathProofs.Erdos151.CliqueBlocks

/-! Restoring a vertex by lone edges. In the link of x we need an
independent set meeting every maximal clique, including singletons.
All graphs keep the original vertex type throughout the reduction. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {x : V} {I : Finset V}

/-- The neighbors of x not joined to y form an independent set. -/
def MissedIndependent (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ u v, G.Adj x u → G.Adj x v → ¬ G.Adj y u → ¬ G.Adj y v → ¬ G.Adj u v

/-- It suffices to test the cliques of the host through x. -/
def LinkChoice (G : SimpleGraph V) (x : V) (I : Finset V) : Prop :=
  Independent G I ∧ ∀ C : Finset V, x ∈ C → 2 ≤ C.card → G.IsClique (C : Set V) →
    (∀ z, (∀ w ∈ C, G.Adj z w) → z ∈ C) → ∃ y ∈ C, y ∈ I ∧ G.Adj x y

variable [Fintype V]

/-- In any host, a clique lying inside a neighborhood extends by
the center. Its neighborhood can contain triangles in this argument. -/
theorem transversal_of_neighborhood (G : SimpleGraph V) (x : V) :
    Transversal G (univ \ neighborsIn G univ x) := by
  intro C _ _ maximal
  by_contra none
  have all (w) (m : w ∈ C) : G.Adj x w := by
    by_contra miss
    exact none ⟨w,m,mem_sdiff.mpr ⟨mem_univ _,fun n => miss (mem_neighbors.mp n).2⟩⟩
  exact (all x (maximal x all)).ne rfl

/-- If the neighbors of x missed by y are independent, take all
of them. This includes y itself. A missed clique would extend by y. -/
theorem LinkChoice.of_pair {y : V} (e : G.Adj x y)
    (sep : MissedIndependent G x y) :
    ∃ I, LinkChoice G x I := by
  refine ⟨(neighborsIn G univ x).filter fun u => ¬ G.Adj y u,?_,?_⟩
  · intro u v i j
    exact sep u v (mem_neighbors.mp (mem_filter.mp i).1).2
      (mem_neighbors.mp (mem_filter.mp j).1).2 (mem_filter.mp i).2 (mem_filter.mp j).2
  intro C i _ clique maximal
  obtain ⟨u,m,miss⟩ : ∃ u ∈ C, ¬ G.Adj y u := by
    by_contra! all
    exact (all y (maximal y all)).ne rfl
  have a : G.Adj x u := clique i m (fun eq => miss (eq ▸ e.symm))
  exact ⟨u,m,mem_filter.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,a⟩,miss⟩,a⟩

omit [Fintype V] in
theorem LinkChoice.block (choice : LinkChoice G x I) :
    BlockChoice G {x} (fun u v => u = x ∧ v ∈ I ∨ v = x ∧ u ∈ I) := by
  refine ⟨fun _ _ h => h.symm,?_,?_⟩
  · intro u v w m a b e i j _
    have ux := mem_singleton.mp m
    exact choice.1 ((i.resolve_right fun h => a.ne (ux.trans h.1.symm)).2)
      ((j.resolve_right fun h => b.ne (ux.trans h.1.symm)).2) e
  intro C n clique maximal u i j
  have xc : x ∈ C := (mem_singleton.mp j) ▸ i
  obtain ⟨v,k,m,e⟩ := choice.2 C xc n clique maximal
  exact ⟨x,xc,mem_singleton_self _,v,k,e,Or.inl ⟨rfl,m⟩⟩

/-- No new triangle arises when the selected spokes are restored.
In particular, this operation preserves every old lone edge. -/
theorem HasReduction.restore (choice : LinkChoice G x I)
    (off : HasReduction (inside G (univ.erase x))) : HasReduction G := by
  have eq : (univ : Finset V) \ {x} = univ.erase x := by
    ext y
    simp
  rw [← eq] at off
  exact HasReduction.restore_block choice.block off

end Erdos151
