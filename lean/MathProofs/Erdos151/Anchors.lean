import MathProofs.Erdos151.Residual
import MathProofs.Erdos151.Mean

/-! Two adjacent anchors. Each leaf pair stays outside the opposite
neighborhood, so both pairs survive and all common neighbors are charged
to both deletion sets. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {R : Finset V} {x y : V}

def pool (G F : SimpleGraph V) (R : Finset V) (x y : V) :=
  (neighborsIn F R x \ neighborsIn G R y).erase y

/-- This works at every codegree. Outside the opposite neighborhood,
the candidate pool cannot be a clique. Otherwise its size is at most two.
Together with y it has at most one edge. The rest of the link is independent,
so any coloring away from x extends across x. -/
theorem pool_pair (core : Core G F) (hk : G.CliqueFree 4)
    (supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ R) (e : F.Adj x y) :
    ∃ J ⊆ pool G F R x y, J.card = 2 ∧ Independent G J := by
  let P := pool G F R x y
  let J := insert y P
  let N := neighborsIn F univ x
  have sub : P ⊆ neighborsIn G R x := by
    intro u h
    have a := mem_neighbors.mp (mem_sdiff.mp (mem_erase.mp h).2).1
    exact mem_neighbors.mpr ⟨a.1,core.1 a.2⟩
  have tf := (neighborhood_free G hk R x).1
  by_cases large : 3 ≤ P.card
  · exact pair_of_three (fun _ _ _ a b c => tf (sub a) (sub b) (sub c)) large
  have out : ∀ u ∈ P, ¬ G.Adj y u := by
    intro u h f
    exact (mem_sdiff.mp (mem_erase.mp h).2).2
      (mem_neighbors.mpr ⟨(mem_neighbors.mp (sub h)).1,f⟩)
  have rest {u : V} (m : u ∈ N \ J) :
      u ∈ neighborsIn G R x ∧ G.Adj y u := by
    obtain ⟨n,notJ⟩ := mem_sdiff.mp m
    have f := (mem_neighbors.mp n).2
    have hr := supp f.symm
    refine ⟨mem_neighbors.mpr ⟨hr,core.1 f⟩,?_⟩
    by_contra no
    have uy : u ≠ y := fun eq => notJ (mem_insert.mpr (Or.inl eq))
    exact notJ (mem_insert_of_mem (mem_erase.mpr ⟨uy,mem_sdiff.mpr
      ⟨mem_neighbors.mpr ⟨hr,f⟩,fun a => no (mem_neighbors.mp a).2⟩⟩))
  have ind : Independent G (N \ J) := fun _ _ a b =>
    tf (mem_neighbors.mpr ⟨supp e.symm,core.1 e⟩) (rest a).1 (rest b).1 (rest a).2 (rest b).2
  obtain ⟨A,B,h⟩ := core.smaller (inside_le (R := univ.erase x)) e
    (fun q => notMem_erase _ _ q.2.1)
  have red := (h.red.trans inside_le).trans core.1
  have blue := (h.blue.trans inside_le).trans core.1
  have redEdge : ¬ Independent A P := fun i => core.no_split h
    (i.insert_of (b := y) (fun _ a p => out _ a (red p))) (ind.subgraph blue)
  unfold Independent at redEdge
  push Not at redEdge
  obtain ⟨u,v,hu,hv,r⟩ := redEdge
  have pair : P = {u,v} := (eq_of_subset_of_card_le
    (show ({u,v} : Finset V) ⊆ P by simp [insert_subset_iff,singleton_subset_iff,hu,hv])
    (by simp only [card_pair_eq_two_iff.mpr r.ne]; omega)).symm
  have no := h.disjoint (mem_univ _) (mem_univ _) r
  have bi : Independent B P := by
    rw [pair]
    intro a b ha hb f
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact f.ne rfl
    · exact no f
    · exact no f.symm
    · exact f.ne rfl
  exact (core.no_split h.flip
    (bi.insert_of (b := y) (fun _ a p => out _ a (blue p))) (ind.subgraph red)).elim

def block (G : SimpleGraph V) (R J : Finset V) (x : V) := neighborsIn G R x \ J

theorem pool_sub {J : Finset V} (core : Core G F) (j : J ⊆ pool G F R x y) :
    J ⊆ neighborsIn G R x := by
  intro u h
  have a := mem_neighbors.mp (mem_sdiff.mp (mem_erase.mp (j h)).2).1
  exact mem_neighbors.mpr ⟨a.1,core.1 a.2⟩

theorem side_legal {J S : Finset V} (core : Core G F) (e : F.Adj x y)
    (j : J ⊆ pool G F R x y) (i : Independent G J)
    (s : S ⊆ R) (avoid : ∀ z ∈ S, z ∉ block G R J x) :
    (∀ z ∈ {x,y} ∪ S, ¬ Lone G x z) ∧ Independent G (neighborsIn G ({x,y} ∪ S) x) := by
  have keep {z : V} (hz : z ∈ {x,y} ∪ S) (edge : G.Adj x z) : z ∈ insert y J := by
    rcases mem_union.mp hz with a | a
    · simp only [mem_insert,mem_singleton] at a
      exact mem_insert.mpr (Or.inl (a.resolve_left edge.ne.symm))
    · exact mem_insert_of_mem (Classical.byContradiction fun nz =>
        avoid z a (mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨s a,edge⟩,nz⟩))
  have ind : Independent G (insert y J) := by
    apply i.insert_of
    intro z hz f
    have p := mem_sdiff.mp (mem_erase.mp (j hz)).2
    exact p.2 (mem_neighbors.mpr ⟨(mem_neighbors.mp p.1).1,f⟩)
  refine ⟨?_,ind.subset fun _ a => keep (mem_neighbors.mp a).1 (mem_neighbors.mp a).2⟩
  intro z hz l
  rcases mem_insert.mp (keep hz l.1) with rfl | h
  · exact core.not_lone e l
  · exact core.not_lone (mem_neighbors.mp (mem_sdiff.mp (mem_erase.mp (j h)).2).1).2 l

theorem pair_details (core : Core G F)
    (supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ R) (e : F.Adj x y)
    {J K : Finset V} (j : J ⊆ pool G F R x y) (k : K ⊆ pool G F R y x)
    (ij : Independent G J) (ik : Independent G K) :
    ∃ S ⊆ R, Legal G {x,y} S ∧
      (neighborsIn G R x).card + (neighborsIn G R y).card + S.card ≥
        R.card + J.card + K.card + (neighborsIn G R x ∩ neighborsIn G R y).card ∧
      J ⊆ S ∧ ∀ z ∈ S, G.Adj y z → z ∈ K := by
  let X := block G R J x
  let Y := block G R K y
  let S := R \ (X ∪ Y)
  have sr : S ⊆ R := sdiff_subset
  have left : y ∈ X := mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨supp e.symm,core.1 e⟩,
    fun a => (mem_erase.mp (j a)).1 rfl⟩
  have right : x ∈ Y := mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨supp e,core.1 e.symm⟩,
    fun a => (mem_erase.mp (k a)).1 rfl⟩
  have avX (z : V) (h : z ∈ S) : z ∉ X := fun a =>
    (mem_sdiff.mp h).2 (mem_union.mpr (.inl a))
  have avY (z : V) (h : z ∈ S) : z ∉ Y := fun a =>
    (mem_sdiff.mp h).2 (mem_union.mpr (.inr a))
  refine ⟨S,sr,⟨?_,?_⟩,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro z a h
    simp only [mem_insert,mem_singleton] at a
    rcases a with rfl | rfl
    · exact avY _ h right
    · exact avX _ h left
  · intro z a
    simp only [mem_insert,mem_singleton] at a
    rcases a with rfl | rfl
    · exact side_legal core e j ij sr avX
    · rw [show ({x,z} : Finset V) = {z,x} from pair_comm _ _]
      exact side_legal core e.symm k ik sr avY
  · have inc : neighborsIn G R x ∩ neighborsIn G R y ⊆ X ∩ Y := by
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,fun h =>
        (mem_sdiff.mp (mem_erase.mp (j h)).2).2 b⟩,
        mem_sdiff.mpr ⟨b,fun h => (mem_sdiff.mp (mem_erase.mp (k h)).2).2 a⟩⟩
    have xy := card_le_card inc
    have hx : X.card = (neighborsIn G R x).card - J.card :=
      card_sdiff_of_subset (pool_sub core j)
    have hy : Y.card = (neighborsIn G R y).card - K.card :=
      card_sdiff_of_subset (pool_sub core k)
    have hx' := card_le_card (pool_sub core j)
    have hy' := card_le_card (pool_sub core k)
    have union := card_union_add_card_inter X Y
    have rem : S.card = R.card - (X ∪ Y).card := card_sdiff_of_subset
      (union_subset (sdiff_subset.trans (filter_subset _ _)) (sdiff_subset.trans (filter_subset _ _)))
    omega
  · intro z hz
    have m := mem_sdiff.mp (mem_erase.mp (j hz)).2
    have a := mem_neighbors.mp m.1
    refine mem_sdiff.mpr ⟨a.1,?_⟩
    intro h
    rcases mem_union.mp h with l | r
    · exact (mem_sdiff.mp l).2 hz
    · exact m.2 (mem_sdiff.mp r).1
  · intro z hz e'
    exact Classical.byContradiction fun no => avY z hz
      (mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨sr hz,e'⟩,no⟩)

theorem retain_pairs (core : Core G F)
    (supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ R) (e : F.Adj x y)
    {J K : Finset V} (j : J ⊆ pool G F R x y) (k : K ⊆ pool G F R y x)
    (ij : Independent G J) (ik : Independent G K) (pos : 0 < J.card) :
    ∃ S ⊆ R, Legal G {x,y} S ∧
      (neighborsIn G R x).card + (neighborsIn G R y).card + S.card ≥
        R.card + J.card + K.card + (neighborsIn G R x ∩ neighborsIn G R y).card ∧
      ∃ z ∈ S, F.Adj x z := by
  obtain ⟨S,s,l,b,js,_⟩ := pair_details core supp e j k ij ik
  obtain ⟨z,hz⟩ := card_pos.mp pos
  exact ⟨S,s,l,b,z,js hz,(mem_neighbors.mp (mem_sdiff.mp (mem_erase.mp (j hz)).2).1).2⟩

theorem two_anchors (core : Core G F) (hk : G.CliqueFree 4)
    (supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ R) (e : F.Adj x y) :
    ∃ S ⊆ R, Legal G {x,y} S ∧
      (neighborsIn G R x).card + (neighborsIn G R y).card + S.card ≥
        R.card + 4 + (neighborsIn G R x ∩ neighborsIn G R y).card ∧
      ∃ z ∈ S, F.Adj x z := by
  obtain ⟨J,j,jn,ij⟩ := pool_pair core hk supp e
  obtain ⟨K,k,kn,ik⟩ := pool_pair core hk supp e.symm
  obtain ⟨S,s,l,n,f⟩ := retain_pairs core supp e j k ij ik (by omega)
  exact ⟨S,s,l,by omega,f⟩

end Erdos151
