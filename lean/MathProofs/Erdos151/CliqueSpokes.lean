import MathProofs.Erdos151.CliqueReduction

/-! Restoring a vertex by lone edges. In the link of x we need an
independent set meeting every maximal clique, including singletons.
All graphs keep the original vertex type throughout the reduction. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {x : V} {I : Finset V}

def HasReduction (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.CliqueFree 4 ∧ KeepsCliques G H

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
    (sep : ∀ u v, G.Adj x u → G.Adj x v → ¬ G.Adj y u → ¬ G.Adj y v → ¬ G.Adj u v) :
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

/-- No new triangle arises when the selected spokes are restored.
In particular, this operation preserves every old lone edge. -/
theorem HasReduction.restore (choice : LinkChoice G x I)
    (off : HasReduction (inside G (univ.erase x))) : HasReduction G := by
  obtain ⟨H,sub,hk,keep⟩ := off
  let F := spokes G H x I
  have inc : F ≤ G := spokes_le (sub.trans inside_le)
  have lone {u} (e : F.Adj x u) : Lone F x u := by
    refine ⟨e,?_⟩
    rintro ⟨v,a,b⟩
    exact choice.1 (spokes_at sub e).2 (spokes_at sub a).2 (inc b)
  have old {u v} (e : H.Adj u v) : F.Adj u v := Or.inl e
  refine ⟨F,inc,?_,?_⟩
  · intro Q q
    have out : x ∉ Q := by
      intro i
      obtain ⟨u,m,v,n,ne⟩ := one_lt_card.mp
        (show 1 < (Q.erase x).card by rw [card_erase_of_mem i,q.2]; decide)
      obtain ⟨ux,j⟩ := mem_erase.mp m
      obtain ⟨vx,k⟩ := mem_erase.mp n
      exact (lone (q.1 i j ux.symm)).2 ⟨v,q.1 i k vx.symm,q.1 j k ne⟩
    have away {u} (i : u ∈ Q) : u ≠ x := fun eq => out (eq ▸ i)
    exact hk Q ⟨fun _ i _ j ne => spokes_away (away i) (away j) (q.1 i j ne),q.2⟩
  intro C n clique maximal free
  by_cases i : x ∈ C
  · obtain ⟨y,j,m,e⟩ := choice.2 C i n clique maximal
    exact free.2 i j (lone (Or.inr ⟨e,Or.inl ⟨rfl,m⟩⟩))
  have away {u} (j : u ∈ C) : u ≠ x := fun eq => i (eq ▸ j)
  have mem {u} (j : u ∈ C) : u ∈ univ.erase x := mem_erase.mpr ⟨away j,mem_univ _⟩
  apply keep C n (fun _ j _ k ne => ⟨clique j k ne,mem j,mem k⟩)
    (fun z a => maximal z fun w m => (a w m).1)
  refine ⟨fun _ _ _ j k l a b c => free.1 j k l (old a) (old b) (old c),?_⟩
  intro u v j k edge
  apply free.2 j k
  refine ⟨old edge.1,?_⟩
  rintro ⟨z,a,b⟩
  by_cases eq : z = x
  · subst z
    exact (lone a.symm).2 ⟨v,b.symm,old edge.1⟩
  exact edge.2 ⟨z,spokes_away (away j) eq a,spokes_away (away k) eq b⟩

theorem HasReduction.transfer {k : ℕ} (r : HasReduction G)
    (free : ∀ H : SimpleGraph V, H ≤ G → H.CliqueFree 4 → HasFree H k) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - k ∧ Transversal G T := by
  obtain ⟨H,sub,hk,keep⟩ := r
  obtain ⟨S,size,safe⟩ := free H sub hk
  refine ⟨univ \ S,?_,keep.transversal safe⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

end Erdos151
