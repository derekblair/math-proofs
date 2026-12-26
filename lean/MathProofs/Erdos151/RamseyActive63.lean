import MathProofs.Erdos151.RamseyStarExchange
import MathProofs.Erdos151.RamseyRetainedPair

/-! The two cuts at order 63, with no extra finite hypotheses. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

theorem bound_from_star_cutoffs {V : Type*} [Fintype V] {offset : ℕ}
    (cuts : ActiveCuts.StarCutoffs V offset) (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 62+offset ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  apply transversal_of_core_case G hk h
  intro F bd core
  cases detailed_plan core hk bd with
  | pair u v z R e l m f other size =>
    obtain ⟨w,i,g,ne⟩ := other
    have a : u ∈ ({u,v} : Finset V) := mem_insert_self _ _
    have no : ¬ G.Adj z w := (l.2 u a).2
      (mem_neighbors.mpr ⟨mem_union_right _ m,core.1 f⟩)
      (mem_neighbors.mpr ⟨mem_union_right _ i,core.1 g⟩)
    have live : ActiveIn F (dual G R z) := ⟨w,mem_dual.mpr ⟨i,ne.symm,no⟩,u,g.symm⟩
    have d := protected_degree core bd a l m f
    obtain ⟨I,j,t,b⟩ := cuts.pair core hk bd (by omega) m f.symm live d
    obtain ⟨ok,sz⟩ := glue G l j b
    rw [card_pair_eq_two_iff.mpr e.ne] at sz
    exact ⟨{u,v} ∪ I,by omega,ok⟩
  | star b a c z R ba bc ac l m bz left right size =>
    obtain ⟨U,j,I,i,t,f⟩ := cuts.star core hk bd ba bc l m bz left right (by omega)
    obtain ⟨ok,sz⟩ := glue G j i f
    rw [triple_card ba.ne bc.ne ac] at sz
    exact ⟨{b,a,c} ∪ I,by omega,ok⟩

theorem bound_from_63 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_star_cutoffs .counting G hk n h

end Erdos151
