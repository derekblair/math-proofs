import MathProofs.Erdos151.RamseyStar39

/-! Order 61. The pair keeps two nonadjacent active vertices, and
the star can be rebuilt if every exchange gives a clique. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open ActiveCuts

theorem free_from_61 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 61 ≤ Fintype.card V) (h : Forces V 13) : HasFree G 13 := by
  apply free_of_core_case G hk h
  intro F bd core
  cases detailed_plan core hk bd with
  | pair u v z R e l m f other size =>
    obtain ⟨w,i,g,ne⟩ := other
    have a : u ∈ ({u,v} : Finset V) := mem_insert_self _ _
    have no : ¬ G.Adj z w := (l.2 u a).2
      (mem_neighbors.mpr ⟨mem_union_right _ m,core.1 f⟩)
      (mem_neighbors.mpr ⟨mem_union_right _ i,core.1 g⟩)
    have p : z ∈ active F R := mem_active.mpr ⟨m,u,f.symm⟩
    have q : w ∈ active F R := mem_active.mpr ⟨i,u,g.symm⟩
    obtain ⟨I,j,t,b⟩ := double46 core hk bd (by omega) p q ne no
    obtain ⟨ok,sz⟩ := glue G l j b
    rw [card_pair_eq_two_iff.mpr e.ne] at sz
    exact ⟨{u,v} ∪ I,by omega,ok⟩
  | star b a c z R ba bc ac l m bz left right size =>
    obtain ⟨U,j,I,i,t,f⟩ := star39 core hk bd ba bc l m bz left right (by omega) n
    obtain ⟨ok,sz⟩ := glue G j i f
    rw [triple_card ba.ne bc.ne ac] at sz
    exact ⟨{b,a,c} ∪ I,by omega,ok⟩

theorem bound_from_61 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 61 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_bound G (free_from_61 G hk n h.1)

end Erdos151
