import MathProofs.Erdos151.RamseyActiveFortyTwo

/-! The pair has two nonadjacent survivors. Use one as the next
anchor, keeping the second available even when the first has low degree. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace ActiveCuts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {R : Finset V} {x y : V}

theorem free41_pair (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 41 ≤ R.card) (u : x ∈ R) (e : F.Adj x y) (other : ActiveIn F (dual G R x))
    (d : (neighborsIn G R x).card ≤ 7) : FreeIn G R 10 :=
  descend_pair (k := 9) (m := 35) core hk bd u e other (by decide) (by omega) (by omega)
    (by omega) fun _ _ size a => free35 core hk bd size a

theorem free49_pair (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 49 ≤ R.card) (u : x ∈ R) (e : F.Adj x y) (other : ActiveIn F (dual G R x))
    (d : (neighborsIn G R x).card ≤ 9) : FreeIn G R 11 := by
  by_cases low : (neighborsIn G R x).card ≤ 8
  · exact descend_pair (k := 10) (m := 42) core hk bd u e other (by decide) (by omega)
      (by omega) (by omega) fun _ _ size a => free42 core hk bd size a
  have := active_degree core hk bd e R
  have tf := link core.1 hk R x
  by_cases triple : ∃ I ⊆ neighborsIn F R x, I.card = 3 ∧ Independent G I
  · obtain ⟨I,i,t,f⟩ := triple
    obtain ⟨S,s,keep,size,l⟩ := anchor_residual (m := 42) core u i f (by omega) (by omega)
    exact free_anchor u s l (free42 core hk bd size (retained i keep (by omega)))
  by_contra bad
  obtain ⟨J,j,t,i⟩ := pair_of_three tf (by omega)
  obtain ⟨v,a,w,b,ne⟩ := one_lt_card.mp (show 1 < J.card by omega)
  have two := link_two tf (by omega) triple (j a)
  have edge := (mem_neighbors.mp (j a)).2
  obtain ⟨S,s,keep,size,l⟩ := anchor_residual (m := 41) core u j i (by omega) (by omega)
  have := lost_neighbors core.1 u s l (keep a) edge
  have := degree_cap (k := 10) hk bad v
  have live : ActiveIn F (dual G S v) :=
    ⟨w,mem_dual.mpr ⟨keep b,ne.symm,i a b⟩,x,(mem_neighbors.mp (j b)).2.symm⟩
  exact bad (free_anchor u s l (free41_pair core hk bd size.ge (keep a) edge.symm live (by omega)))

theorem finish64 (hk : G.CliqueFree 4) (bd : Bounded G) (core : Core G F)
    (n : 64 ≤ Fintype.card V) : HasFree G 13 := by
  cases cut_plan core hk bd with
  | pair u v z R e l m f other size =>
    obtain ⟨w,i,g,ne⟩ := other
    have a : u ∈ ({u,v} : Finset V) := mem_insert_self _ _
    have no : ¬ G.Adj z w := (l.2 u a).2
      (mem_neighbors.mpr ⟨mem_union_right _ m,core.1 f⟩)
      (mem_neighbors.mpr ⟨mem_union_right _ i,core.1 g⟩)
    have live : ActiveIn F (dual G R z) := ⟨w,mem_dual.mpr ⟨i,ne.symm,no⟩,u,g.symm⟩
    have d := protected_degree core bd a l m f
    obtain ⟨I,j,t,h⟩ := free49_pair core hk bd (by omega) m f.symm live d
    obtain ⟨ok,sz⟩ := glue G l j h
    rw [card_pair_eq_two_iff.mpr e.ne] at sz
    exact ⟨{u,v} ∪ I,by omega,ok⟩
  | star A R a l keep size =>
    obtain ⟨v,_,w,m,f⟩ := keep
    have live : ActiveIn F R := ⟨w,m,v,f.symm⟩
    obtain ⟨I,i,t,j⟩ := trim_active (k := 10) (m := 42) live (by decide) (by omega)
      (fun _ _ sz b => free42 core hk bd sz b)
    obtain ⟨ok,sz⟩ := glue G l i j
    exact ⟨A ∪ I,by omega,ok⟩

end ActiveCuts

/-- The H = 13 target from order 64, without additional finite inputs. -/
theorem bound_from_64 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 64 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core => ActiveCuts.finish64 hk bd core n

end Erdos151
