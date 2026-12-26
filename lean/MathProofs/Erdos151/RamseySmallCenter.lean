import MathProofs.Erdos151.RamseyCliqueLinks

/-! Local data common to the two-vertex and four-vertex reductions.
A small center is a vertex at which every ordered pair test fails. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Q : Finset V} {x y u v : V}

theorem live_inside (G : SimpleGraph V) (U : Finset V) (x : V) :
    liveLink (inside G U) univ x ⊆ liveLink G univ x := by
  intro y m
  obtain ⟨j,no⟩ := mem_sdiff.mp m
  have e := (mem_neighbors.mp j).2
  refine mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,e.1⟩,?_⟩
  intro l
  apply no
  refine mem_filter.mpr ⟨mem_univ _,e,?_⟩
  rintro ⟨z,a,b⟩
  exact (mem_filter.mp l).2.2 ⟨z,a.1,b.1⟩

structure SmallCenter (G : SimpleGraph V) (Q : Finset V) (x : V) : Prop where
  four : G.IsNClique 4 Q
  bad : ¬ Determined G Q
  mem : x ∈ Q
  low : (liveLink G univ x).card ≤ 6
  fail : ∀ y ∈ Q, x ≠ y → ¬ MissedIndependent G x y

theorem SmallCenter.pair (h : SmallCenter G Q x) (j : y ∈ Q) (ne : x ≠ y) :
    ∃ u ∈ outsiders G Q x, G.Adj y u ∧
      (∀ v ∈ outsiders G Q x, G.Adj y v → v = u) ∧ (outsiders G Q x).card = 3 ∧
      G.IsClique (↑((outsiders G Q x).erase u) : Set V) :=
  outside_pair h.four h.bad h.mem j ne h.low (h.fail y j ne)

/-- An outsider on a pair must miss some other member of Q.
Otherwise the pair determines Q by uniqueness. -/
theorem SmallCenter.missing (h : SmallCenter G Q x) (j : y ∈ Q) (ne : x ≠ y)
    (m : u ∈ outsiders G Q x) (e : G.Adj y u) : ∃ r ∈ Q, ¬ G.Adj r u := by
  obtain ⟨w,_,_,unique,_,_⟩ := h.pair j ne
  by_contra! all
  apply h.bad
  refine ⟨x,h.mem,y,j,ne,?_⟩
  intro z k a xa ya za
  by_cases aq : a ∈ Q
  · exact h.four.1 k aq za
  have eq := (unique a (outside_of_triangle xa (h.four.1 h.mem j ne) ya aq) ya).trans
    (unique u m e).symm
  rw [eq]
  exact all z k

/-- When two distinct outsiders are used by partners, the third
sees both, by the two missed edges. -/
theorem third_outsider (m : u ∈ outsiders G Q x) (n : v ∈ outsiders G Q x) (ne : u ≠ v)
    (size : (outsiders G Q x).card = 3)
    (a : G.IsClique (↑((outsiders G Q x).erase u) : Set V))
    (b : G.IsClique (↑((outsiders G Q x).erase v) : Set V)) :
    ∃ z ∈ outsiders G Q x, z ≠ u ∧ z ≠ v ∧
      ∀ w ∈ outsiders G Q x, z ≠ w → G.Adj z w := by
  let D := outsiders G Q x
  have sub : ({u,v} : Finset V) ⊆ D := insert_subset m (singleton_subset_iff.mpr n)
  have pos : 0 < (D \ {u,v}).card := by
    rw [card_sdiff_of_subset sub,card_pair_eq_two_iff.mpr ne]
    change 0 < (outsiders G Q x).card - 2
    omega
  obtain ⟨z,t⟩ := card_pos.mp pos
  obtain ⟨k,out⟩ := mem_sdiff.mp t
  have zu : z ≠ u := fun eq => out (mem_insert.mpr (.inl eq))
  have zv : z ≠ v := fun eq => out (mem_insert.mpr (.inr (mem_singleton.mpr eq)))
  refine ⟨z,k,zu,zv,?_⟩
  intro w l zw
  by_cases wu : w = u
  · exact b (mem_erase.mpr ⟨zv,k⟩) (mem_erase.mpr ⟨fun e => ne (wu.symm.trans e),l⟩) zw
  exact a (mem_erase.mpr ⟨zu,k⟩) (mem_erase.mpr ⟨wu,l⟩) zw

end Erdos151
